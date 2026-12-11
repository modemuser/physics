# Run 2004: predictions (written before any computation; Lead G1)

**Task:** From $\kappa_m = 1 + h \, u_{\text{end}}(m)^2 / (2 \sin^2(\pi m / h))$ (`CRY-1759`), compute and verify exact algebraic expressions for every mirror's factors $\kappa$ (`E9`, `E13`, `E18`, `E25`, `E38`), test whether `E38`'s roots express cleanly in $\cos(2\pi m / 30)$ and $\varphi$ (golden ratio, $\varphi^2 = \varphi + 1$, writing $\sqrt{5}$ as $2\varphi - 1$ and never writing `sqrt(5)`), and determine whether a single closed formula in $(k, h, m)$ covers all mirrors or where the `E8` branch breaks uniformity.

**Searched first:**
1. `.venv/bin/python scripts/registry.py find kappa mirror pocket` and `.venv/bin/python scripts/seen.py kappa mirror pocket`.
2. `.venv/bin/python scripts/registry.py find Coxeter plane factor E38 E25` and `.venv/bin/python scripts/seen.py Coxeter plane factor E38 E25`.
3. `SPINE-INDEX.md` (section `HL-47: The turn above E8`, `turn-above-e8`) and `registry/headlines.json`.
Found on file: `CRY-1759` (run 1997: pocket $P = \ker \Phi_h(c_N)$ splits on node $k+1$ into $E_k + A_{h-1}$ in both standard and bipartite orders, intertwines $c_N$ with $c_k$ in the same sense, and has $\langle p, p \rangle_N = \kappa_m \langle u, u \rangle_k$ per Coxeter plane, with the by-hand formula checked to 10 digits and minimal polynomials given); `CRY-1753`, `CRY-299`, `CRY-318`, `CRY-328`, `CRY-681`, `CRY-685`, `CRY-1127` ($\varphi$ convention). Not on file: exact algebraic proof of $\kappa_m$ from $G_k^{-1} G$, exact closed forms of $\kappa_m$ for `E25` and `E38` in cyclotomic cosines / $\varphi$, and any unified formula or algebraic obstruction across $E_3 \dots E_8$.

**Objects:**
For $(N, k, h) \in \{(9, 3, 6), (9, 4, 5), (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)\}$ (and the full characteristic polynomial of $c_k$ where $E_k$ has secondary cyclotomic factors: $\Phi_2$ at $E_{13}$, $\Phi_3$ at $E_{18}$, $\Phi_2$ at $E_{25}$), in both standard order (`4,2,3,5,1,6,7,8,9,...`) and bipartite order:
- Exact matrix $G_k^{-1} G$ on the pocket $P = \ker \Phi_h(c_N)$.
- Exact adjacency eigenvectors $u(m)$ of $E_k$ with eigenvalue $2 \cos(\pi m / h)$ and exact algebraic values of $\kappa_m = 1 + h \, u_{\text{end}}(m)^2 / (2 \sin^2(\pi m / h))$.

## Predictions

**P1 (Exact algebraic expressions for E9, E13, E18, E25).**
- `E9` ($k=3, h=6$, $E_3 = A_2 \times A_1$): $\kappa = 3$ on $\Phi_3$ ($m=2, 4$) and $\kappa = 4$ on $\Phi_2$ ($m=3$).
- `E9` ($k=4, h=5$, $E_4 = A_4$): $\kappa = \varphi + 2$ ($m=1, 4$) and $\kappa = 3 - \varphi$ ($m=2, 3$), matching $\kappa^2 - 5\kappa + 5 = 0$.
- `E13` ($k=5, h=8$, $E_5 = D_5$): $\kappa = 3 + \sqrt{2}$ ($m=1, 7$) and $\kappa = 3 - \sqrt{2}$ ($m=3, 5$) on $\Phi_8$ (with $u_5(m)^2 = 1/8$ constant across odd $m$), and $\kappa = 3$ on $\Phi_2$ ($m=4$).
- `E18` ($k=6, h=12$, $E_6$): $\kappa = 4 + \sqrt{3}$ ($m=1, 11$) and $\kappa = 4 - \sqrt{3}$ ($m=5, 7$) on $\Phi_{12}$, and $\kappa = 3$ on $\Phi_3$ ($m=4, 8$).
- `E25` ($k=7, h=18$, $E_7$): $\kappa = 5 + 4 \cos(2\pi j / 18)$ for $j \in \{1, 5, 7\}$ on $\Phi_{18}$, matching $\kappa^3 - 15\kappa^2 + 63\kappa - 73 = 0$, and $\kappa = 4$ on $\Phi_2$ ($m=9$). I predict $j = m$ directly for $m \in \{1, 5, 7\}$, though I have not checked whether $m \mapsto j$ could be a permutation of $\{1, 5, 7\}$.
- All of these hold identically in both standard and bipartite orders.

**P2 (Exact minimal polynomial and roots of E38).**
For `E38` ($k=8, h=30$, $E_8$), the exact characteristic polynomial of $G_k^{-1} G$ on $\ker \Phi_{30}(c_{38})$ is $\kappa^4 - 34\kappa^3 + 336\kappa^2 - 1294\kappa + 1711$, and $\kappa_m$ from the adjacency eigenvector formula matches all 4 roots identically (for $m \in \{1, 7, 11, 13\}$, paired with $30 - m$).

**P3 (E38 in $\cos(2\pi m / 30)$ and $\varphi$).**
Since $E_8$ is bipartite, $u_8(m)^2$ depends only on $\lambda^2 = 4\cos^2(\pi m / 30) = 2 + 2\cos(2\pi m / 30)$, so every $\kappa_m$ lies in the degree-4 totally real cyclotomic subfield $\mathbb{Q}(\cos(2\pi / 30)) = \mathbb{Q}(\cos(\pi/15))$, whose Galois group is cyclic of order 4 with unique quadratic subfield $\mathbb{Q}(\varphi)$.
- Therefore, over $\mathbb{Q}(\varphi)$, $\kappa^4 - 34\kappa^3 + 336\kappa^2 - 1294\kappa + 1711$ MUST factor into two quadratics with coefficients in $\mathbb{Z}[\varphi]$ (or $\mathbb{Q}(\varphi)$), giving exact nested-radical expressions in $\varphi$ and one square root over $\mathbb{Q}(\varphi)$.
- Furthermore, each $\kappa_m$ is a polynomial of degree $\le 3$ in $\cos(2\pi m / 30)$ over $\mathbb{Q}$.
- **Where I do not know:** I do NOT know whether `E38`'s $\kappa_m$ takes a simple 1-harmonic form $a + b\cos(2\pi m / 30) + c\,\varphi$ or requires multiple harmonics $\cos(2\pi m / 30), \cos(4\pi m / 30), \cos(6\pi m / 30)$. My guess is that it resists a single-cosine linear form $a + b\cos(2\pi m / 30)$ (unlike $E_4 \dots E_7$), because the $E_8$ branch ($r = 5$) introduces a higher-degree trigonometric ratio in $u_8(m)^2$.

**P4 (Uniform formula in $(k, h, m)$ and where $E_8$ breaks uniformity).**
- No single linear-in-cosine formula $A(k) + B(k)\cos(2\pi m / h)$ covers all mirrors: $E_4$ has $3 + 2\cos(2\pi m / 5)$ (constant $k - 1 = 3$), $E_5$ and $E_6$ have $(k - 2) + 2\cos(2\pi m / h)$, $E_7$ jumps in coefficient to $(k - 2) + 4\cos(2\pi m / 18)$, and $E_8$ is expected to break linearity in $\cos(2\pi m / 30)$ altogether.
- **Where I do not know:** I do not yet know the exact closed form of $u_{\text{end}}(m)^2$ in terms of the arm lengths $(p, q, r) = (2, 3, k-3)$ of $T(2, 3, k-3)$, nor why the trigonometric cancellation leaves a degree-1 expression in $\cos(2\pi m / h)$ up through $E_7$ ($r=4$) and fails at $E_8$ ($r=5$). I predict that writing $u_{\text{end}}(m)^2$ cleanly in terms of Chebyshev / $\sin$ polynomials of $(p, q, r)$ will pinpoint algebraically where $r=5$ ($E_8$) breaks uniformity.
