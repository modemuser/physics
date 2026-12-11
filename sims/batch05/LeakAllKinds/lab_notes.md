# Lab Notes: A3 `LeakAllKinds`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "leak parallel copies 1/n^3"` -> 0 hits; `"dark matter 5.4 steady count"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "leak 1/n^3"` -> 0 hits; `"5.4 dark"` -> 0 hits.
- Inspected `sims/batch4/GravityByStorey/part3_stack_bridges.py`, `extra_checks.py`, and `notes/batch4/GravityByStorey.md` for exact conventions (`union`, `flux_share`, `half_bridge`, 3D BCC quotient and 4D spacetime).
- `ls -la sims/batch5/LeakAllKinds notes/batch5/LeakAllKinds.md` -> both free.

## Rules tested for "confined" and "balance at a crossing" (`22` configurations across `6` families)
With all 70 kinds present in $M_7 \cong \mathbb{Z}^8$, every place $p \in \mathbb{Z}^8$ lies in 1 copy of each of the 70 kinds, and each of the 8 links $\{n_1..n_8\}$ belongs to $\binom{7}{3} = 35$ kinds. We test 22 rule/parameter configurations across 6 rule families:
- **Rule R0 (All 70 kinds active everywhere, `16*delta` degree-normalized `(I-P_8)u = delta`, `8*delta` `union`, & `8*delta` `flux_share` across 35 kinds per link).**
- **Rule R1a (3D BCC stack $S_0^{(n)}$ along $n_5$ bridged by the $4$ $k=3$ bridges, `union`, `flux_share_additive` with `a_coup = 4, scale_S0 = 4`, and `half_bridge`).**
- **Rule R1b (Two-sided infinite 3D BCC stack $S_0^{(n)}$ along $n_5$ via Bloch $k_n \in [0,\pi]$ with $k=2$ bridges ONLY: confined, 1 bridge $B_1$, 3 Fano bridges, 6 planes / 18 $k=2$ bridges `union` and `flux_share`).**
- **Rule R1c (4D spacetime stack $S_0^{(n)}$ along $n_5$ met by a 4-link $k=3$ bridge $B_4 = \{1,2,3,5\}$ on the single codim-1 hyperplane $a_4 = 0$, `union` and `flux_share`, both 4D point source and static $w_0$-line source).**
- **Rule R2 (Uniform weak-leak conductance $\epsilon \in \{1, 0.1, 10^{-2}, 10^{-3}, 10^{-4}, 10^{-6}\}$ on outside links $\{n_5..n_8\}$ everywhere in 7D static space $\text{BCC}_3 \times \mathbb{Z}^4$, plus `BCC x Z` conservation check).**
- **Rule R3 (Point-coupled 1D stack: copies $S_0^{(n)}$ coupled ONLY at isolated place $\vec{x}=0$ with conductance $\kappa \in \{1, 0.1, 10^{-3}\}$).**

## Predictions (written BEFORE initial script run)
1. **Rule R0 (All 70 kinds equally active everywhere):**
   - Reduces identically to the isotropic 8-link $E_{16}$ Laplacian.
   - A static $w_7$-line source falls as $1/r^5$ inside $S_0$ and $1/n^5$ across $n$ (a point source in 8D falls as $1/R^6$). Neither $1/n^3$ nor $1/r$ survives.
2. **Rule R1a (`3D BCC k=3 stack`):**
   - The $4$ bridges of overlap $k = 3$ ($\{1,2,3,5\}, \{1,2,4,5\}, \{1,3,4,5\}, \{2,3,4,5\}$) span all of 3D BCC at every $n$ (codimension 0 in 3D), turning $(x,y,z,n)$ into a **4D** lattice:
     - (a) Across $n$: falloff changes from $1/n^3$ to **$1/n^2$**.
     - (b) Inside $S_0^{(0)}$: falloff changes from $1/r$ to **$1/r^2$**; Newton's $1/r$ law is lost.
3. **Rule R1b (`3D BCC k=2 only`) & R1c (`4D k=3 hyperplane`):**
   - With ONLY the 18 $k=2$ bridges in 3D (`R1b`), codimension remains $1$ along 6 planes $\Sigma$.
   - For `R1c`, initially predicted codim-1 scaling might yield $\sim 1/n^3$ (point) or $\sim 1/n^2$ (line).
4. **Rule R2 (Uniform weak leak $\epsilon \ll 1$ on outside links $\{n_5..n_8\}$):**
   - Crossover radius $r_* \sim 1/\sqrt{\epsilon}$: preserves $1/(\pi r)$ at $1 \ll r \ll r_*$ and crosses to $r^{-5}$ at $r \gg r_*$.
   - Initially guessed potential loss at $r \ll r_*$ might be $O(\epsilon)$ or $O(\sqrt{\epsilon}\,r)$, and $u(0, n)$ at large $n$ would decay as $\epsilon^{5/2}/n^5$ or $\epsilon/n^5$.
   - **Exact conservation theorem for Part (d) under any translation-invariant rule:** Summing over all $\vec{n} \in \mathbb{Z}^4$ sets $k_\perp = 0$, so $u_{\text{own}}(r) + \sum_{\vec{n} \neq 0} u_{\vec{n}}(r) = G_{S_0}(r)$. Thus **no translation-invariant rule can keep loss $< 10^{-3}$ while making equal-density neighbour gain $\sim 5.4\times$ our own**.
5. **Part (d) rotation curves & profile around a neighbouring copy source:**
   - Around a point source in $n=1$, $u_{\text{gain}}(r)$ is a **smooth cored halo** monotonically decreasing with $r$ — **no flat rotation curve ($v_c^2 = \text{const}$)** can arise at any range of $r$.
   - **Rule R3** was added during exploration for isolated point crossings along $S_0$: giving exact $1/r$ inside every copy (even $n=1$) and exponential decay $r_{\text{exp}}^n$ across $n$.

## Results (computed via `analyze.py`, saved in `results.json`)
1. **Combinatorics:** Each of the 8 links belongs to $\binom{7}{3} = 35$ of the 70 kinds. Along link $n_5$, the 35 bridging kinds break down by overlap with $S_0 = \{1,2,3,4\}$ as $4$ ($k=3$), $18$ ($k=2$), $12$ ($k=1$), and $1$ ($k=0$).
2. **Rule R0 (All 70 kinds active everywhere):**
   - Under degree-normalized `(I - P_8)u = delta` (`16*delta` Laplacian, static along `w_7 = (1,...,1)` in $A_7^*$, vs $w_0$-static $\text{BCC}_3\times\mathbb{Z}^4$ computed in `R2` at $\epsilon=1$): $u(0) = G_7(0) = 1.0788522$ (`t>400` tail `1.029e-7` included; `stayed = 0.77437` vs exact $G_3(0) = 1.3932039$), asymptote $C_7 = \frac{3\sqrt{2}}{4\pi^3} = 0.034208$.
   - Under fixed `8*delta` source consistent with `R1`–`R3`: `union` ($L_{E_{16}} u = 8\delta$) gives $u(0) = 0.5394261$ (`stayed = 0.38718`, $C_7 = \frac{3\sqrt{2}}{8\pi^3} = 0.017104$); `flux_share` ($35\,L_{E_{16}} u = 8\delta$) gives $u(0) = 0.0154122$ (`stayed = 0.01106`, $C_7 = \frac{3\sqrt{2}}{280\pi^3} = 0.000489$). All decay as **$1/r^5$** and **$1/n^5$** in 7D static space (`1/R^6` in 8D).
3. **Rule R1a (3D BCC stack along $n_5$ with the 4 $k=3$ bridges included):**
   - `union` (`a_coup=1, scale_S0=1`): `stayed = 0.682858`, $n^2 u(24) = 0.101465$, $r^2 u(24) = 0.101317$ (exact $1/n^2, 1/r^2$; $u_{\text{conf}}(0) = 1.3932039$).
   - `flux_share_additive` (`a_coup=4, scale_S0=4`, `alpha_eff = 1` since all 4 $k=3$ bridges share $n_5$): `stayed = 0.170714`, $n^2 u(24) = 0.025366$, $r^2 u(24) = 0.025329$.
   - `half_bridge` (`a_coup=0.5, scale_S0=1`): `stayed = 0.771851`, $n^2 u(24) = 0.071711$, $r^2 u(24) = 0.143347$.
4. **Rule R1b (Two-sided infinite $n \in \mathbb{Z}$ stack with $k=2$ bridges only — exact $L=\infty$ Schur complement + $L=22$ uniform `N_kn=36` Bloch):**
   - **Exact $L=\infty$ 2D Fourier + Schur-complement (`1_bridge_B1`, $y_2 = y_3$, `Nu=160`):** `u(0) = 0.808948`, $n^3 u(n) = 0.1158, 0.2229, 0.3172, 0.3923, 0.4312, 0.4453$ at $n = 1, 2, 4, 8, 16, 32$. Inside copy $n=0$, **$u(r) \propto r^{-3/2}$ everywhere** (no off-plane $1/r$ regime when the source sits on the crossing plane!): at $m=16$, $r^{1.5} u = 0.0915$ on-plane `(m,0,0)`, `0.1193` off-plane `(m,2m,3m)`, and `0.1537` perpendicular `(0,0,m)`.
   - **Larger $L=22$ uniform `N_kn=36` box (`confined u(0)=1.376544`):** `1_bridge_B1` (`0.80791`), `3_Fano_bridges_union` (`0.58339`), `6_planes_18_k2_union_uniform` (`bridge_mult=1`: `u(0)=0.415533`, smooth monotonic decay `u(1)=0.04664 > u(2)=0.02589`, `n^3 u(8, 12) = 0.7661, 0.8371`), vs weighted `6_planes_18_k2_union_mult3` (`bridge_mult=3` on `shift_x`, `weight=1` on `n_5`: `u(0)=0.21215`, parity dip `u(1)=0.01984 < u(2)=0.02281`, `n^3 u(8, 12) = 0.7453, 0.9588`) and `6_planes_18_k2_flux_share` (`u(0)=0.06779`, `n^3 u(12) = 0.6462`).
5. **Rule R1c (4D spacetime stack along $n_5$ met by 4-link $B_4 = \{1,2,3,5\}$ on $a_4=0$, `Nu=56` $t^5$ Duffy + exact analytic $k_n$):**
   - **4D point source:** `union` gives `stayed = 0.756771`, decays as **$1/n^5$** ($n^5 u = 1.165, 1.254, 1.236, 1.222$ at $n=4,8,16,32$); `flux_share` gives `stayed = 0.485747`, **$1/n^5$** ($n^5 u \to 1.188$ at $n=32$).
   - **Static $w_0$-line source:** `union` gives `stayed = 0.713250`, decays as **$1/n^3$** ($n^3 u \to 0.248$ at $n=32$); `flux_share` gives `stayed = 0.468548`, **$1/n^3$** ($n^3 u \to 0.246$ at $n=32$). Inside copy $n=0$ along `(m,0,0)` on the $a_4=0$ hyperplane, $u(r)$ breaks $1/r$ and decays as **$r^{-3/2}$** ($m^{1.5} u = 0.1907..0.1931$ `union`, `0.1590..0.1923` `flux_share` at $m=1..16$).
6. **Rule R2 (Uniform weak leak $\epsilon$ on $\{n_5..n_8\}$ in 7D $\text{BCC}_3 \times \mathbb{Z}^4$):**
   - Crossover radius $r_* = 1/\sqrt{\epsilon}$.
   - Potential relative loss at $r \ll r_*$ scales as $O(\sqrt{\epsilon}\,r)$ (`c_0 sqrt(eps)` constant shift), while Newton's $1/r^2$ force relative loss scales as $O(\epsilon r^2)$. At $r \gg r_*$, $u \sim r^{-5}$ and across $n$, $u \sim n^{-5}$ with coefficient scaling as **$\sqrt{\epsilon}$** (e.g. at $n=16$: $n^5 u = 0.02500, 0.007862, 0.002486, 0.000786, 0.000249, 2.486\times 10^{-5}$ as $\epsilon$ steps $1 \to 10^{-6}$).
   - **Conservation check (`BCC x Z` at $\epsilon = 0.1, r = 10$, integrated out to `t = 1e10`):** Summing $|n_5| < 300$ (`0.0315770`) + Lorentzian tail `2 * sqrt(0.1) / (pi^2 * 299.5)` (`0.0002140`) gives `0.03179093` vs $G_{\text{conf}}(10) = 0.03179093$ (relative difference **`1.05e-7`**).
7. **Rule R3 (Point-coupled 1D stack, conductance $\kappa$ at $\vec{x}=0$):**
   - Exact $1/r$ inside both $n=0$ and $n=1$ (uncored $1/r$ around crossing!), stayed fractions `0.7677, 0.9669, 0.99965` ($\kappa = 1, 0.1, 10^{-3}$), exponential decay $r_{\text{exp}}^n$ ($r_{\text{exp}} = 0.1314, 0.01683, 0.000174$).
8. **Part (d) profile around $n=1$ point source:**
   - Smooth cored halo under `R1a`/`R2` ($v_c^2 \propto r^2$ inside core, $r^{-2}$ or $r^{-5}$ outside), uncored $1/r$ ($v_c^2 \propto 1/r$) under `R3`: **no flat rotation curve** under any rule.

## Slips and limits (explicitly flagged failed predictions & v1/v2 bug fixes)
- **Status:** Exploration: leads, not results.
- **Failed pre-run predictions:**
  1. `R1c`: Pre-run expectation guessed $1/n^3$ (point) / $1/n^2$ (line) for the $k=3$ hyperplane bridge in 4D, and an initial buggy implementation added a phantom `+4.0` to `inv_GB` (making $B_4$ a 5D bulk bridge). Removing that phantom `+4.0` reveals true 4-link hyperplane decays are **$1/n^5$ (point)** and **$1/n^3$ (static line)** (only a 5D bulk $\mathbb{Z}^5$ stack gives $1/n^3$ point / $1/n^2$ line, which also breaks $1/r$ inside our copy).
  2. `R2` $u(0,n)$ $\epsilon$-scaling: Pre-run guessed $\epsilon^{5/2}/n^5$ or $\epsilon/n^5$; computed values actually scale as **$\sqrt{\epsilon}/n^5$** (since integrating $(r_\parallel^2 + n^2/\epsilon)^{-2}$ along $w_7$ or $t$ near $\sqrt{\epsilon} \to 0$ picks up $\sqrt{\epsilon}/n^5$? Specifically, in 7D $\text{BCC}_3 \times \mathbb{Z}^4$, $t \sim n^2/\epsilon$ gives $\epsilon^{-2} \cdot t^{-5/2} \cdot \sqrt{\epsilon}$? Actually $(4\pi\epsilon t)^{-2} (4\pi t)^{-3/2} dt$ integrated at peak $t \sim n^2/(4\epsilon)$ gives $\epsilon^{-2} (\epsilon/n^2)^{5/2} = \mathbf{\sqrt{\epsilon}/n^5}$! Our own algebraic scaling in prediction line 30 matched $\sqrt{\epsilon}/n^5$ only once $\epsilon^{-2}$ from $(4\pi\epsilon t)^{-2}$ is kept, contradicting the hasty guess $\epsilon^{5/2}$!).
  3. `R2` potential-loss scaling: Sharpened from $O(\epsilon)$ or $O(\sqrt{\epsilon}\,r)$ to $O(\sqrt{\epsilon}\,r)$ in $u$ and $O(\epsilon r^2)$ in force.
- **Earlier script bugs fixed:** Corrected `R1a` `flux_share_additive` from `a_coup=2` to `4`, reconciled `R0` `8*delta` vs `16*delta`, replaced the half-space `R1b` solver with two-sided Bloch $k_n$, and removed the spurious `8.0` factor in the `BCC x Z` Lorentzian tail.
