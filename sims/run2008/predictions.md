# Run 2008 Predictions (closed before writing or running `run.py`)

**Task:** Pass mass triangles $a + b + h = 0$ directly through $E_{38}$'s modem and the mirror tower ($E_{13}, E_{18}, E_{25}, E_{38}$) using non-separable bilinear pocket pairings ($\langle a, K_8^{-1} b\rangle$, $\langle a, (I - K_8^{-1})b\rangle$, $\langle a, K_8 b\rangle$, $\langle a, \Pi_m b\rangle$ for $m \in \{1, 7, 11, 13\}$, $\langle a, \Pi_A b\rangle$, $\langle a, \Pi_B b\rangle$, and $\langle \Pi_P a, \Pi_P b\rangle$ via $\Pi_P$ at $E_{13}, E_{18}, E_{25}$) plus $E_{38}$ pocket-norm / Mercator leg weights ($n(a)$, $N_{38}(a) = \alpha/\omega$, $\exp(\pm\phi_{38}(a))$, $1/\kappa_{\text{eff}}$), across `standard` and `bipartite` reflection orders and carrying both tick's five places (plain 5-2 AND Class C) and older 4 copies.

---

## Structural Predictions (before PDG comparison)

1. **P1 — Lifting the up-type zero WITHOUT mirrors (plain 5-2):**
   - For any $C_8$-self-adjoint operator $O$ on $E_8$, $a + b + h = 0$ forces the exact polarization identity
     $$\langle a, O b\rangle = \frac{1}{2}\Bigl(\langle h, O h\rangle - \langle a, O a\rangle - \langle b, O b\rangle\Bigr).$$
     In plain 5-2 up ($3 \times 3$ on $P^c$), $h_{ij} = -(Q_i + u^c_j) = h_{ji}$, so $\langle Q_i, O u^c_j\rangle - \langle Q_j, O u^c_i\rangle = -\frac{1}{2}\bigl[(Q(Q_i) - Q(u^c_i)) - (Q(Q_j) - Q(u^c_j))\bigr]$.
   - Therefore, **separable** leg weights $w_L(a) w_R(b)$ and $h$-only weights $w(h)$ will keep up-type rank $\le 2$ (det $= 0$), whereas **non-separable** bilinear pairings $\langle a, K_8^{-1} b\rangle$, $\langle a, (I - K_8^{-1})b\rangle$, $\langle a, K_8 b\rangle$, $\langle a, \Pi_m b\rangle$ ($m=1,7,11,13$), and tower pairings at $E_{13}, E_{18}, E_{25}$ **will lift the up-type zero to rank 3** (for generic $P$ and on the colour trace $\sum_c U_c U_c^\dagger$).
   - **Genuine uncertainty:** Because $S_A(r) = \langle r, \Pi_A r\rangle$ takes only **two** values ($\frac{6}{5} - \frac{2}{5}\varphi$, $\frac{4}{5} + \frac{2}{5}\varphi$) across all 240 roots (`CRY-1768`), $S_A(Q_i) - S_A(u^c_i)$ might collapse to equal values across $i \in P^c$ for some placements $P$ or colours, leaving $\langle a, \Pi_A b\rangle$ and $\langle a, \Pi_B b\rangle$ at rank 2 on some $(P, c)$ pairs; I do not know which $(P, c)$ survive at rank 3 for $\Pi_A, \Pi_B$. Likewise, I do not know whether blind roots at $E_{13}$ (6 blind roots) or $E_{18}$ (4) kill any entry to leave rank $< 3$ on specific placements.

2. **P2 — Breaking `lepton = down`:**
   - Every non-separable bilinear pairing and Mercator leg weight will break `lepton = down` (`M_L` vs individual colour `M_{D,c}` and colour trace $\sum_c M_{D,c} M_{D,c}^\dagger$) across plain 5-2, Class C, and older 4 copies, and **none** of the non-separable pairings will reduce to a uniform scalar multiple `lepton = c * down` across generations.
   - **Genuine uncertainty:** Whether the trace $\sum_c M_{D,c} M_{D,c}^\dagger$ keeps the lepton/down overall scale at $O(1)$ (rather than the $5\text{--}200\times$ overshoot seen for colour-summed frame weights in `run1995`), and whether any single placement preserves `lepton = c * down` accidentally for $\Pi_A/\Pi_B$.

3. **P3 — Mass hierarchies (eigenvalue ratios):**
   - Since $n(r) \in [370/1711, 894/1711]$ (ratio $2.42$), $\kappa_m \in [3.23, 20.48]$ (ratio $6.34$), and $N_{38}(r) \in [2.83, 8.25]$ (ratio $2.92$), I predict that at unit amounts ($\phi(h) = 1$) the down-type and lepton mass hierarchies $m_3 / m_1$ will stay **$O(1)$ to $O(10)$** (not $10^2\text{--}10^5$).
   - **Genuine uncertainty:** For plain 5-2 up (where the diagonal is $0$ and the determinant is $U_{12} U_{23} U_{31} + U_{13} U_{32} U_{21}$, a small perturbation off antisymmetry), or for single-plane channels $\langle a, \Pi_m b\rangle$ where individual matrix entries can nearly vanish, near-cancellation could produce $m_1 \ll m_2 \approx m_3$ with $m_3 / m_1 \gg 10$. I do not know how large $m_3 / m_1$ reaches on plain 5-2 up or $\Pi_m$.

4. **P4 — `standard` vs `bipartite` reflection orders:**
   - While all operator eigenvalues ($\kappa_m$, $S_A$ multiset, $n(r)$ multiset) agree between `standard` and `bipartite` orders, individual root assignments differ (`CRY-1768`, `CRY-1759`). Thus I predict that for a fixed placement (`P` in plain 5-2, fixed Class C placement, or fixed older copy), the mass spectra and ratios **will change** between `standard` and `bipartite` orders.
   - **Genuine uncertainty:** Whether the *unordered multiset* of spectra across all 10 pairs $P$ (or all 60 Class C placements) is preserved between `standard` and `bipartite`, and whether the rank-3 lifting behaviour in plain 5-2 up survives in both orders.

5. **P5 — Class C pattern and older 4 copies:**
   - In Class C, entries that sum over two root pairs `(x, y)` may change relative signs/weights under bilinear pairings, possibly breaking the `1+2` zero pattern in some pairings while preserving rank 3.
   - In older 4 copies, base `W = 1` gives `4x4` equal-pair spectra `(m1, m1, m2, m2)` and `3x3` rank-2 (`m1 = 0`) for `u`, `d`, and `e`; I predict bilinear pairings break the `4x4` degeneracy into 4 distinct masses and lift `3x3` subtables to **rank 3** for `u`, `d`, and `e`.

---

## Pre-Committed Guide Tolerances (evaluated ONLY after all exact structure is recorded)

Measured masses from `sims/run1926/pdg/` (`d, u, s, c, b, t, e, mu, tau`, exact same extraction as `run1987` and `run2003`; never fitted):
- **Gate G1 (Amount-free / unit-amount spectra, $\phi(h) = 1$):** Any rank-3 spectrum $(m_1 \le m_2 \le m_3)$ passes the within-kind ratio test against up $(m_c/m_u, m_t/m_c)$, down $(m_s/m_d, m_b/m_s)$, or lepton $(m_\mu/m_e, m_\tau/m_\mu)$ iff **both** ratio discrepancies satisfy $\max(r_{\text{pred}}/r_{\text{meas}}, r_{\text{meas}}/r_{\text{pred}}) \le 1.3$.
  - **Prediction:** **0** unit-amount spectra will pass G1 on up, down, or lepton (because $O(1)\text{--}O(10)$ ratios or $(m_1 \ll m_2 \approx m_3)$ will miss the measured $(589, 136)$, $(19.8, 45.1)$, $(207, 16.8)$ hierarchies).
- **Gate G2 (Free-amount `down -> lepton` and tied `up -> down` via colour trace $\sum_c M_c M_c^+$, and separately flagged colour mean $\frac{1}{3}\sum_c M_c M_c^+$):** Solve for positive amounts $(a, b, v)$ (Class C) or $(h_1, h_2, h_3)$ (older `3x3`) or $(v, a, b, c)$ matching PDG $(d, s, b)$, predict $(e, \mu, \tau)$. PASS iff all 3 `pred/meas` lie in $[0.5, 2.0]$ AND both within-kind ratios lie within factor $1.3$. (Same for tied `up -> down`.)
  - **Prediction:** A small fraction of Class C `down -> lepton` cases (order $\sim 0$ to $5\%$) may pass G2 in one reflection order (consistent with `run2003`'s `8/3330`), **0** will pass identically in both `standard` and `bipartite` orders on the same placement and weight, and **0** tied `up -> down` cases will pass.
