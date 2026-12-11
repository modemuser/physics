# Predictions for Run 2005 (E38 quartic vs E9 modem)

Written BEFORE writing or running `run.py`.

## Setup and conventions
- Two reflection orders tested throughout:
  - `standard`: `E38` order `[4,2,3,5,1,6,7,8,9,...,38]`, `E8` Coxeter order `[4,2,3,5,1,6,7,8]`, `E9` tick `W` order `(4,2,3,5,1,6,7,8,0)` (`physics.tick.STANDARD_ORDER`).
  - `bipartite`: `E38` order `[2,3,5,7,9,...,37, 1,4,6,8,10,...,38]`, `E8` order `[2,3,5,7, 1,4,6,8]`, `E9` tick `W` order `(2,3,5,7,0, 1,4,6,8)` (matching `run1997`/`run2004`). (The reverse bipartite order `1,4,6,8,...` then `2,3,5,7,0,...` merely inverts `c_8` and `W`, leaving `J_8`, `J_W`, and all eigenspace projectors unchanged.)
- Both labellings carried: older labels (`physics.labels.old_label`: copies 1..4, 16 states) and tick's-frame labels (`physics.labels.tick_frame_label`: 5 places `1,2,3,4,X` and kinds).
- Golden ratio convention: `\varphi` (or `phi`) for positive root of `\varphi^2 - \varphi - 1 = 0`, so `\sqrt{5} = 2\varphi - 1`.

## Predictions

### 1. Orthogonal projection overlaps between E38's four 2D Coxeter planes and E9's tick W subspaces (in E8)
- `E38`'s pocket $P = \ker \Phi_{30}(c_{38})$ restricts bijectively onto $E_8$, intertwining $c_{38}|_P$ with $c_8$ (`CRY-1759`), so its four 2D Coxeter planes ($m = 1, 11$ carrying $\varphi+2$ and $m = 7, 13$ carrying $3-\varphi$) correspond in $E_8$ to the four 2D eigenspaces of $J_8 = c_8 + c_8^{-1}$, while `E9`'s tick $W$ decomposes $E_8$ orthogonally into $1 + 1 + 2 + 2 + 2$: fixed line $b$ ($\Phi_1$), period-2 line $u_2$ ($\Phi_2$), period-3 plane ($\Phi_3$), and period-5's $72^\circ$ ($\varphi+2$) and $144^\circ$ ($3-\varphi$) planes ($\Phi_5$).
- Because $W = s_\theta c_8$ (in standard order) does not commute with $c_8$, **I predict** that the individual overlaps $\operatorname{Tr}(\Pi_m \Pi_{\text{tick}})$ will generally be non-integer algebraic numbers in $\mathbb{Q}(\cos(\pi/15))$ (not 0, 1, or 2), and the principal angles will mostly be strictly between $0$ and $\pi/2$.
- **I do NOT know** whether the pair projectors $\Pi_A = \Pi_1 + \Pi_{11}$ and $\Pi_B = \Pi_7 + \Pi_{13}$ show a strong asymmetry between $\Pi_{5,72}$ and $\Pi_{5,144}$ (e.g. $\operatorname{Tr}(\Pi_A \Pi_{5,72}) > \operatorname{Tr}(\Pi_A \Pi_{5,144})$), or whether the overlap matrix is the same or different between `standard` and `bipartite` orders (since `bip` does not satisfy $W = s_\theta c_8$ with $s_\theta$ outside $c_8$).

### 2. Root-by-root $\mathbb{Q}(\varphi)$ pair weights $S_A(r) = |r_1|^2 + |r_{11}|^2$ and $S_B(r) = |r_7|^2 + |r_{13}|^2$
- Since $\Pi_B$ is the $\mathbb{Q}(\varphi)$-Galois conjugate of $\Pi_A$ and $\Pi_A + \Pi_B = I_8$, **I predict** that for every root $r$, $S_A(r) = 1 + c(r)(2\varphi - 1)$ and $S_B(r) = 1 - c(r)(2\varphi - 1)$ with $c(r) \in \mathbb{Q}$.
- **Modem's ring-of-five energies & counts $(E, Q, u, N, \psi^2)$:** Because $c_8$ and $W$ do not commute, **I predict** $S_A(r)$ will NOT be an exact function of $(E, Q, u, N, \psi^2)$ or of $(|P_{5,72}r|^2, |P_{5,144}r|^2)$ root-by-root (there will be scatter within count classes and within $W$-rings). **I do NOT know** how strongly $S_A(r)$ correlates with $|P_{5,72}r|^2 - |P_{5,144}r|^2$ or with $u, |f|$.
- **Older 4 copies and 16 states:** From `CRY-1764` (Copy 4 has 47.2% mean weight on $\kappa_4 = 20.48$, which lies in $P_1 \subset S_A$), **I predict** Copy 4 will have a distinctly larger mean $S_A$ than Copy 3, and $S_A$ will differ root-by-root between `standard` and `bipartite` orders.
- **Tick's 5 places (`1,2,3,4,X`) and kinds:** **I do NOT know** whether $S_A(r)$ or its class means correlate with tick's 5 places or kinds (noting from `CRY-1759` that `E38`'s total $n(r)$ is not a function of tick's kind).
- **Returned `E12` frames $(T, m^2)$ projected onto $P_1 + P_{11}$ vs $P_7 + P_{13}$:** Since $\Pi_P = \Pi_{P_A} + \Pi_{P_B}$ is Galois-conjugate over $\mathbb{Q}(\varphi)$, **I predict** the returned link vectors split as $f(r) = f_A(r) + f_B(r)$ with $T_A(r), T_B(r)$ Galois conjugates summing to $T(r)$, and $m_A^2(r), m_B^2(r)$ Galois conjugates. **I do NOT know** whether $T_A$ or $m_A^2$ separates Copy 3 vs Copy 4 cleanly or reveals an exact relation to $E_9$ frames.

### 3. Algebraic identities relating $K_8 = 5I + 4J_8 + 2J_8^2$ to `E9`'s `E3 + E4` mirror operators ($\kappa = 3$ and $\kappa = \varphi+2, 3-\varphi$)
- **I predict** the appearance of $3(\varphi + 2)$ and $3(3 - \varphi)$ inside the quadratic discriminants of $P_{38}(\kappa)$ comes from the Chinese-remainder splitting of $c_8$ (order $30 = 6 \times 5$) into its order-6 part $c_8^5$ (giving $c_8^5 + c_8^{-5} = I$ and $\sin^2(5\pi m/30) = 3/4$, the factor $3$ from $\Phi_3/\Phi_6$ where `E9/E3` has $\kappa = 3$) and its order-5/10 part $c_8^3, c_8^6$ (giving $c_8^3 + c_8^{-3} = J_8^3 - 3J_8 \in \{\varphi, 1-\varphi\}$ and $4\sin^2(2\pi m/5) \in \{\varphi + 2, 3 - \varphi\}$, the `E9/E4` factors).
- **I do NOT know** whether $K_8$ itself admits a simple polynomial expression in terms of $c_8^5$ and $c_8^3$ or direct commutator/intertwining identities with `E9`'s $E_3$ and $E_4$ projectors in $E_9$.
