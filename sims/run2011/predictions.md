# Predictions for Run 2011 (written before writing or running `run.py`)

## Scope
1. Exact Galois / $(\mathbb{Z}/30\mathbb{Z})^\times$ decomposition of all 30 DFT modes ($k = 0..29$) and complete mapping to Coxeter polynomials $P_n$ across $E_1 \dots E_{39}$ (and all $n \ge 1$ via periodicity of $(t-1)P_n(t)$ on roots of unity), especially the repeated returns of `CRY-1769` (`E9, E13, E14, E15, E18, E21, E25, E30, E38, E39`).
2. Exact projection of `E38`'s 30-step pocket wave $v_t = c_{38}^t \Pi_P r = (u(t), 0, w(t))$ (and comparison with unprojected $c_{38}^t r$ and with `physics.frame.frame(u(t))`) onto `E12`'s four null links $n_1 \dots n_4$, computing exact $f_{38}(t)$, own time $T(t)$, squared rest length $m^2(t)$, time-averages, RMS norms $\sum_t f_{38}(t)^2$, and 30-mode DFT power across all 8 $c_8$-orbits of matter roots in both `old_label` and `tick_frame_label`, and in `standard`, `bipartite`, and at least one other reflection order (`c'` = `std_8 + [9] + [38..10]`, plus `lit` = `[38..1]`).

All $\sqrt{5}$ will be written via $\varphi$ ($\varphi^2 = \varphi + 1$, $\sqrt{5} = 2\varphi - 1$).

---

## Predictions

### Part 1: 30 DFT modes & cyclotomic factors of $P_n$
- **P1.1 (Mode orbits under $(\mathbb{Z}/30\mathbb{Z})^\times$):**
  Under $k \mapsto u k \pmod{30}$ for $u \in (\mathbb{Z}/30\mathbb{Z})^\times = \{1, 7, 11, 13, 17, 19, 23, 29\} \cong \mathbb{Z}_2 \times \mathbb{Z}_4$, the 30 modes partition into 8 orbits indexed by divisor $d = 30/\gcd(k, 30) \mid 30$:
  - **8 $E_9$ modes:** $d=1$ ($\Phi_1$: $\{0\}$), $d=2$ ($\Phi_2$: $\{15\}$), $d=3$ ($\Phi_3$: $\{10, 20\}$), $d=5$ ($\Phi_5$: $\{6, 12, 18, 24\}$).
  - **8 primitive $E_{38}$ modes:** $d=30$ ($\Phi_{30}$: $\{1, 7, 11, 13, 17, 19, 23, 29\}$).
  - **14 mixed-period modes:** $d=6$ ($\Phi_6$: $\{5, 25\}$), $d=10$ ($\Phi_{10}$: $\{3, 9, 21, 27\}$), $d=15$ ($\Phi_{15}$: $\{2, 4, 8, 14, 16, 22, 26, 28\}$).
  Modding out $\pm 1$ (real 2-planes), $\Phi_5$ gives 2 planes, $\Phi_{10}$ gives 2 planes, $\Phi_{15}$ gives 4 planes, $\Phi_{30}$ gives 4 planes.

- **P1.2 (Which $P_n$ vanish on which 30th roots of unity):**
  Among the repeated returns of `CRY-1769`:
  - $E_9$: $\Phi_1^2 \Phi_2 \Phi_3 \Phi_5$ (all 8 $E_9$ modes $d \in \{1,2,3,5\}$).
  - $E_{13}$: $\Phi_2 \Phi_8$ (only $d=2$, $k=15$, among 30th roots; $\Phi_8$ off-cycle).
  - $E_{14}$: $\Phi_5$ ($d=5$, $k \in \{6,12,18,24\}$).
  - $E_{15}$: $\Phi_2 \Phi_3$ ($d=2,3$, $k \in \{10,15,20\}$).
  - $E_{18}$: $\Phi_3 \Phi_{12}$ (only $d=3$, $k \in \{10,20\}$, among 30th roots; $\Phi_{12}$ off-cycle).
  - $E_{21}$: $\Phi_2 \Phi_3 \Phi_8$ ($d=2,3$ among 30th roots; $\Phi_8$ off-cycle).
  - $E_{25}$: $\Phi_2 \Phi_{18}$ (only $d=2$, $k=15$, among 30th roots; $\Phi_{18}$ off-cycle).
  - $E_{30}$: $\Phi_3 \Phi_{12}$ (only $d=3$, $k \in \{10,20\}$, among 30th roots; $\Phi_{12}$ off-cycle).
  - $E_{38}$: $\Phi_{30}$ ($d=30$, all 8 primitive modes).
  - $E_{39}$: $\Phi_2 \Phi_3 \Phi_5$ ($d=2,3,5$, 7 of 8 $E_9$ modes; $k=0$ absent).

- **P1.3 (Absence of the 14 mixed-period modes $\Phi_6, \Phi_{10}, \Phi_{15}$ from ALL $P_n$):**
  Using $(t-1)P_n(t) = t^{n-2}(t^3 - t - 1) + (t^3 + t^2 - 1)$ (so vanishing at a root of unity $\zeta_d$ depends only on $n \bmod d$), we verified by hand for $d=6$ that $|\zeta_6^3 - \zeta_6 - 1|^2 = |\zeta_6^3 + \zeta_6^2 - 1|^2 = 7$ while $(\zeta_6 - 3)/(-2 - \zeta_6) = (8 - 5\zeta_6)/7 \notin \mathbb{Z}[\zeta_6]$, so $\Phi_6 \nmid P_n$ for ALL $n \ge 1$. We predict the same holds for $\Phi_{10}$ and $\Phi_{15}$: **none of the 14 mixed-period modes ($\Phi_6, \Phi_{10}, \Phi_{15}$) vanishes on $P_n$ for any $n \ge 1$.**

### Part 2: Projecting $v_t = c_{38}^t \Pi_P r$ onto $E_{12}$'s four null links $n_1 \dots n_4$
- **P2.1 (Orbit invariance & exact projection formulas):**
  - Because $c_{38} \operatorname{Lift}(u) = \operatorname{Lift}(c_8 u)$ and $[c_8, K_8^{-1}] = 0$, $v_t(c_8^s r) = v_{t+s}(r)$ for all $r \in E_8$. Therefore time-averages, RMS norms $\sum_t f_{38, i}(t)^2$, $\sum_t T(t)^2$, $\sum_t m^2(t)$, and all 30 DFT powers are **strictly constant across all 30 roots in each $c_8$-orbit $O_0 \dots O_7$**.
  - For the orthogonal projection $\Pi_{L_4}(v_t) = \sum_{i=1}^4 f_{38, i}(t) n_i$ in $E_{38}$, using $G_{L_4}^{-1} = I_4 - \frac{1}{3} J_4$, $u(t) \perp L_4$, $v_t[8] = 0$, and $p_1 = w_{10}(t)$, $p_j = w_{9+j}(t) - w_{8+j}(t)$ ($j=2,3,4$):
    - $\sum_{j=1}^4 p_j(t) = w_{13}(t)$,
    - $T(t) = \sum_{i=1}^4 f_{38, i}(t) = -\frac{1}{3} w_{13}(t)$,
    - $f_{38}(t+15) = -f_{38}(t)$ and $T(t+15) = -T(t)$, so the time-averages of $f_{38, i}(t)$ and $T(t)$ over $t=0..29$ are **identically zero** on all 8 orbits.
    - $m^2(t) = -\langle \Pi_{L_4} v_t, \Pi_{L_4} v_t \rangle = T(t)^2 - \sum_{i=1}^4 f_{38, i}(t)^2$ satisfies $m^2(t+15) = m^2(t)$ (period 15).

- **P2.2 (DFT support):**
  - $f_{38, i}(t)$ and $T(t)$ are supported **exclusively on the 8 primitive $\Phi_{30}$ modes** ($k \in \{1,7,11,13,17,19,23,29\}$); all 22 other modes vanish identically.
  - $m^2(t)$ vanishes identically on all 15 odd modes ($d \in \{2, 6, 10, 30\}$) and is supported on the even modes ($d \in \{1, 3, 5, 15\}$), transferring power into the $\Phi_{15}$ mixed-period modes (as well as $\Phi_1, \Phi_3, \Phi_5$).

- **P2.3 (What we do NOT know beforehand):**
  - **Do not know:** Whether $\langle m^2 \rangle = \frac{1}{30} \sum_{t=0}^{29} m^2(t)$ for $\Pi_{L_4}(v_t)$ is positive (time-like on average), negative (space-like on average), or changes sign across the 8 orbits $O_0 \dots O_7$, or whether individual $m^2(t)$ change sign along the 30 ticks.
  - **Do not know:** Whether $\sum_t f_{38, i}(t)^2$ depends on the link index $i \in \{1, 2, 3, 4\}$ or is equal across $i=1..4$, and whether the sorted orbit invariants of $\Pi_{L_4}(v_t)$ ($\sum_t f_{38, i}^2$, $\langle T^2 \rangle$, $\langle m^2 \rangle$) agree or differ across `standard`, `bipartite`, `c'` (`std_8 + [9] + [38..10]`), and `lit` (`[38..1]`). We expect `c'` (which reverses nodes $10..38$ while keeping $c_8$ fixed) to change the relative phases of $w_{10..13}(t)$ and thus potentially change $\langle T^2 \rangle$ and $\langle m^2 \rangle$.
  - **Do not know:** Exact quantitative relation between $\Pi_{L_4}(v_t)$ and `physics.frame.frame(u(t))` (though we predict `frame(u(t))` is also 30-periodic, $t+15$ antisymmetric, supported on $\Phi_{30}$, and constant on each $c_8$-orbit).
  - **Unprojected $c_{38}^t r$:** Because $P_{38}$ has the Salem factor ($\lambda_{38} > 1$), we predict $\Pi_{L_4}(c_{38}^t r)$ grows exponentially over $t=0..29$, is NOT periodic or constant across a $c_8$-orbit, and spreads DFT power across all 30 modes.
  - **Labelling (`old_label` vs `tick_frame_label`):** We predict every $c_8$-orbit contains matter roots in both labellings, and that `standard` vs `c'` share identical root-to-orbit memberships while `standard` vs `bipartite` vs `lit` permute root-to-orbit assignments under fixed labellings.
