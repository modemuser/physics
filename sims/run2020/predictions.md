# Run 2020 Pre-Registered Predictions

**Date:** 2026-12-06  
**Labelling:** `old_label` (`physics.labels.old_label`: Copies `1, 2, 3, 4` natively at storeys `6, 7, 8, 8` -> mirrors `(E18, E25, E38, E38)`, zero arbitrary place choices; `tick_frame_label` noted only for cross-reference of `10` vs `5bar`).  
**Regimes:** `standard` vs `bipartite_g8_tits` (full $\tilde{g}_8 \in \operatorname{Aut}(\mathfrak{e}_8)$ Tits lift).  
**Status:** Written and closed **before** writing or running `sims/run2020/run.py`.

---

## P1. Exact $\tilde{g}_8$ Order Invariance (`standard` vs `bipartite_g8_tits`)
- **Prediction:** All forward models combining `(E18, E25, E38, E38)` leg weights (symmetric, `10`-vs-`5bar`, mirror-distance products, $\lambda_N^m$, $\kappa_m$, $n_{E_N}(r)$), Hermitian pairings $h_O$ ($O \in \{I, K_8^{-1}, I-K_8^{-1}, Q_{18}, Q_{25}\}$ and $J_{13}$), and $4\times 4$ Copy-4 Schur seesaw + CKM + $J_{\text{CKM}}$ will match **100% identically** (to `< 1e-12`) between `standard` and `bipartite_g8_tits`, extending `CRY-1777` and `CRY-1778`.

## P2. Double Hierarchy ($m_1 \ll m_2 \ll m_3$) & Schur vs $4\times 4$ Accuracy
- **Prediction:** Unlike `run2016` (`0/280` double-hierarchical models when Copies 1..3 had unit weights), adding hierarchical `(E18, E25, E38)` weights $S_1 \ll S_2 \ll S_3$ will yield double hierarchy ($m_2/m_1 \ge 10$ AND $m_3/m_2 \ge 10$) in at least `25%` of forward models — specifically when `TH_3p1_E12` supplies diagonal $O(S_3^2)$ at $(3,3)$ or when the effective Copy-4 seesaw parameter $\tilde{\Lambda}_4 = \Lambda_4 / (S_4^{(L)} S_4^{(R)})$ is $O(1\text{--}20)$.
- **Specific failure expectation for `only4_E12sgn` at large $\tilde{\Lambda}_4$:** Because $M_{33} = 0$ in `only4_E12sgn`, when $\tilde{\Lambda}_4 \gg S_3/S_2$ (e.g. $\tilde{\Lambda}_4 \in \{1711, \lambda_{38}^{29}\}$), the $(2,3)$ off-diagonal block $\sim S_2 S_3$ will dominate the seesaw $(3,3)$ term $\sim S_3^2/\tilde{\Lambda}_4$, collapsing $m_2 \approx m_3 \sim S_2 S_3$ and leaving **only one** large gap ($m_1 \ll m_2 \approx m_3$).
- **Schur vs $4\times 4$:** Relative discrepancy on the light 3 singular values will be $\lesssim 1/\tilde{\Lambda}_4^2$ when $\tilde{\Lambda}_4 \gg 1$ (and larger when $\tilde{\Lambda}_4 \sim O(1)$).

## P3. Forward Structural Models vs PDG / $M_Z$ (`10`-vs-`5bar` vs Symmetric)
- **Prediction (Symmetric leg weights):** With $S_k^{(10)} = S_k^{(\bar{5})}$, `u`, `d`, and `e` will have similar overall mass spans $m_3/m_1$ (typically within a factor of $\sim 5$, barring accidental $h_O$ cancellation), so **0** symmetric forward models will hit all 9 fermion ratios within `1.3x` at PDG or $M_Z$.
- **Prediction (`10`-vs-`5bar` asymmetric leg weights):** Giving `10` (`u, u^c, d, e^c`) a steeper tower weight than `5bar` (`d^c, e`) makes `u` (`10 x 10`) quadratic relative to `d` (`10 x 5bar`) and `e` (`5bar x 10`), matching the qualitative `up > lep, dn` span hierarchy. Nevertheless, we predict **0** (or at most a tiny handful of) forward discrete structural models will hit **all** 9 fermion ratios + CKM + $J_{\text{CKM}}$ within `1.3x` simultaneously, because `d` ($m_s/m_d < m_b/m_s$) and `e` ($m_\mu/m_e > m_\tau/m_\mu$) have opposite log-spacings curvatures.

## P4. Deductive Inversion (`(S_1, S_2, S_3, \Lambda_4)`) & Log-Ratio Units
- **Prediction (Shared weights):** With 3 dimensionless parameters $(S_1/S_3, S_2/S_3, \tilde{\Lambda}_4)$, deductive inversion will **fail** to fit all 9 fermion ratios + CKM + $J_{\text{CKM}}$ cleanly (worst factor $> 3\times$), because shared weights cannot simultaneously generate $m_t/m_u \sim 10^5$, $m_b/m_d \sim 10^3$, and $V_{us} \approx 0.225$.
- **Prediction (`10`-vs-`5bar` weights):** Adding asymmetric `10`-vs-`5bar` weights (5–6 dimensionless parameters vs 12 targets) will drop the global residual substantially (likely to $\le 2\times$ on masses + CKM), with $\ln(S_3^{(10)}/S_1^{(10)}) / \ln\lambda_{38} \approx 18\text{--}22$ and a smaller (or differently curved) `5bar` hierarchy.
- **Explicitly unknown before running:**
  1. Whether any Hermitian pairing $h_O$ + Copy-4 Schur seesaw can invert the curvature between `d` ($m_2/m_1 < m_3/m_2$) and `e` ($m_2/m_1 > m_3/m_2$) while keeping $S^{(10)}$ and $S^{(\bar{5})}$ common to both.
  2. Whether a single $S^{(10)}$ hierarchy can reconcile $\sqrt{m_u/m_c} \approx 0.041$ with $V_{us} \approx 0.225$ and $J_{\text{CKM}} \approx 3.16\times 10^{-5}$.
  3. Whether the inverted log-ratios $\ln(S_3/S_1)$ and $\ln(S_3/S_2)$ in units of $\ln\lambda_{18}, \ln\lambda_{25}, \ln\lambda_{38}$ land near clean integers (such as $6, 12, 18, 29, 30$).
