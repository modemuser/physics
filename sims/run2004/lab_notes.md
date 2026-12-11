# Run 2004: Exact algebraic factors kappa of the mirrors (Lead G1)

**Question (Lead G1).** From $\kappa_m = 1 + h \, u_{\text{end}}(m)^2 / (2 \sin^2(\pi m / h))$ (`CRY-1759`), compute and verify exact algebraic expressions for every mirror's factors $\kappa$ (`E9`, `E13`, `E18`, `E25`, `E38`), test whether `E38`'s roots express cleanly in $\cos(2\pi m / 30)$ and $\varphi$ (golden ratio, $\varphi^2 = \varphi + 1$), and check whether a single closed formula in $(k, h, m)$ covers all mirrors or where the `E8` branch breaks uniformity.

**Searched first.**
- `.venv/bin/python scripts/registry.py find kappa mirror pocket` and `.venv/bin/python scripts/seen.py kappa mirror pocket`.
- `.venv/bin/python scripts/registry.py find Coxeter plane factor E38 E25` and `.venv/bin/python scripts/seen.py Coxeter plane factor E38 E25`.
- `SPINE-INDEX.md` (`HL-47: The turn above E8`, key `turn-above-e8`) and `registry/headlines.json`.
On file: `CRY-1759` (run 1997: pockets $P = \ker \Phi_h(c_N)$ split on node $k+1$ into $E_k + A_{h-1}$ in standard and bipartite orders, intertwine $c_N$ with $c_k$, and have factors $\kappa_m$ per Coxeter plane checked to 10 digits with minimal polynomials given), `CRY-1753`, `CRY-299`, `CRY-318`, `CRY-328`, `CRY-681`, `CRY-1127` ($\varphi$ convention). Not on file: exact algebraic derivation of $\kappa_m$, exact closed forms of `E25` and `E38` in cyclotomic cosines and $\varphi$, and why uniformity breaks at `E38`.

**Tested** (`run.py`, 100% exact `sympy` rationals, integer matrices, quotient rings $\mathbb{Q}[t]/\langle \min_t \rangle$, and $\mathbb{Z}[\varphi]$; 70-dps `mpmath` only for root-ordering display; `out.txt` 270 lines, `results.json`).
- Pocket Gram ratios $G_k^{-1} G$ on $P = \ker \Phi(c_N)$ for all six mirrors `(N, k, h) = (9, 3, 6), (9, 4, 5), (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)` and the full $E_k$ factors (`E13`: `[2, 8]`, `E18`: `[3, 12]`, `E25`: `[2, 18]`), in BOTH `standard` (`4,2,3,5,1,6,7,8,9,...`) and `bipartite` orders.
- Exact resolvent/adjugate expression $u_{\text{end}}(m)^2 = P_{E_{k-1}}(\lambda_m) / P_{E_k}'(\lambda_m)$ in $\lambda_m = 2\cos(\pi m / h)$ and $t = 2\cos(2\pi m / h) = \lambda_m^2 - 2$, reducing $\kappa_m = 1 + 2h \, u_{\text{end}}(m)^2 / (2 - t)$ modulo each irreducible factor of $\operatorname{charpoly}(A_k)$.
- Exact factorization and root extraction of `E38`'s quartic over $\mathbb{Q}(\varphi)$, and exact basis representations in $\cos(2\pi m / 30)$ and $\varphi$.
- Three-arm Chebyshev decomposition $T(3, 2, r)$ ($r = k - 3$) for $k = 4 \dots 8$ giving $u_{\text{end}}(m)^2 / u_{\text{hub}}(m)^2 = \sin^2(\theta) / \sin^2(r\theta)$ and $\kappa_m = 1 + h \, u_{\text{hub}}(m)^2 / (2\sin^2(r\pi m / h))$.
- **Labels:** All objects and quantities in this run (`Gk^-1 G`, $A_k$, $\kappa_m$) are label-free properties of the diagram $E_N = E_{k+h}$ and its Coxeter planes, identical in standard and bipartite orders. For reference, `CRY-1759` maps these mirrors to older-label copies 1, 2, 3, 4 at storeys 6, 7, 8, 8 (`E18`, `E25`, `E38`, `E38`) and to the five tick-label $e^c$ states at storeys 4..8 (`E9`..`E38`).

## Failed predictions first

1. **P3/P4 mechanism guess FAILED:** I guessed that `E38` resists a linear-in-$\cos(2\pi m / h)$ form because the $E_8$ arm length $r = 5$ introduces a higher-degree trigonometric ratio in $u_8(m)^2$. In fact, $\sin^2(5\pi m / 30) = \sin^2(\pi m / 6) = 1/4$ is **constant** for all $m \in \{1, 7, 11, 13\}$ (just like $\sin^2(2\pi m / 8) = \sin^2(3\pi m / 12) = 1/2$ at $E_5$ and $E_6$), so $u_8(m)^2 / (2\sin^2(\pi m/30)) = 2 u_{\text{hub}}(m)^2$ has no nontrivial denominator at all. The degree jump in $h \, u_{\text{hub}}(m)^2$ from linear to quadratic in $t$ happens already at $E_7$ ($t^2 + t + 1$), not at $E_8$ ($t^2 + 2t + 2$), and $E_7$ collapses back to linear only because $2\sin^2(4\pi m/18) = (t^2 - t)/2$ divides $t^2 + t + 1$ in $\mathbb{Q}[t]/\langle t^3 - 3t - 1 \rangle$.
2. **P3 linearity guess PARTLY FAILED:** I did not know whether `E38` would need degree-3 terms ($\cos(6\pi m/30)$) or resist a linear cosine form completely. In fact, over $\mathbb{Q}$ it is purely **quadratic** in $t = 2\cos(2\pi m/30)$ ($\kappa_m = 2t^2 + 4t + 5$, zero $\cos(6\pi m/30)$ term), and over $\mathbb{Q}(\varphi)$ it **is** linear in $\cos(2\pi m / 30)$ once $s = 2\cos(\pi m / 5) \in \{\varphi, 1 - \varphi\}$ is kept as the quadratic coefficient.

## Results (STRUCTURE first, READING marked)

### 1. Exact pocket polynomials in both orders
In every one of the 9 cases (`E9/E3`, `E9/E4`, `E13`, `E13_full`, `E18`, `E18_full`, `E25`, `E25_full`, `E38`), `charpoly(Gk^-1 G)` is **identical** in `standard` and `bipartite` orders and equals the square of the minimal polynomial (times the secondary linear/quadratic factors when the full characteristic polynomial of $c_k$ is included).

### 2. Exact algebraic expressions for every mirror's factors $\kappa_m$
Setting $t = 2\cos(2\pi m / h) = 2\cos(\text{angle})$ and $u = \cos(2\pi m / h) = t/2$, and using $\varphi$ for the positive root of $\varphi^2 - \varphi - 1 = 0$:
- **E9 / E3** ($k=3, h=6$, $E_3 = A_2 \times A_1$):
  - $\Phi_3$ ($m=2, 4$; $\lambda = \pm 1$, $u_3^2 = 1/2$): $\kappa = 3$.
  - $\Phi_2$ ($m=3$; $\lambda = 0$, $u_2^2 = 1$): $\kappa = 4$.
  - $\operatorname{charpoly}(G_3^{-1} G) = (\kappa - 4)(\kappa - 3)^2$.
- **E9 / E4** ($k=4, h=5$, $E_4 = A_4$):
  - $\Phi_5$ ($m=1, 2$, paired with $5-m$): $t^2 + t - 1 = 0$, $u_4(m)^2 = (t+3)/10$,
    $$\kappa_m = t + 3 = 3 + 2\cos(2\pi m / 5), \qquad \kappa^2 - 5\kappa + 5 = 0.$$
  - Exact values in $\varphi$: $m=1, 4 \implies \kappa = \varphi + 2$; $m=2, 3 \implies \kappa = 3 - \varphi$.
- **E13** ($k=5, h=8$, $E_5 = D_5$):
  - $\Phi_8$ ($m=1, 3$, paired with $8-m$): $t^2 - 2 = 0$, $u_5(m)^2 = 1/8$ (constant),
    $$\kappa_m = t + 3 = 3 + 2\cos(2\pi m / 8) = 3 \pm \sqrt{2}, \qquad \kappa^2 - 6\kappa + 7 = 0$$
    ($+$ for $m=1, 7$; $-$ for $m=3, 5$).
  - $\Phi_2$ ($m=4$): $u_5(4)^2 = 1/2$, $\kappa = 3$.
- **E18** ($k=6, h=12$, $E_6$):
  - $\Phi_{12}$ ($m=1, 5$, paired with $12-m$): $t^2 - 3 = 0$, $u_6(m)^2 = (3 - t)/24$,
    $$\kappa_m = t + 4 = 4 + 2\cos(2\pi m / 12) = 4 \pm \sqrt{3}, \qquad \kappa^2 - 8\kappa + 13 = 0$$
    ($+$ for $m=1, 11$; $-$ for $m=5, 7$).
  - $\Phi_3$ ($m=4, 8$): $u_6(4)^2 = 1/4$, $\kappa = 3$.
- **E25** ($k=7, h=18$, $E_7$):
  - $\Phi_{18}$ ($m=1, 5, 7$, paired with $18-m$): $t^3 - 3t - 1 = 0$, $u_7(m)^2 = (4 - t^2)/18$,
    $$\kappa_m = 2t + 5 = 5 + 4\cos(2\pi m / 18), \qquad \kappa^3 - 15\kappa^2 + 63\kappa - 73 = 0,$$
    matching $j = m$ directly ($m=1 \approx 8.7588$, $m=5 \approx 4.3054$, $m=7 \approx 1.9358$).
  - $\Phi_2$ ($m=9$): $u_7(9)^2 = 1/3$, $\kappa = 4$.
- **E38** ($k=8, h=30$, $E_8$):
  - $\Phi_{30}$ ($m=1, 7, 11, 13$, paired with $30-m$): $t^4 + t^3 - 4t^2 - 4t + 1 = 0$, $u_8(m)^2 = (-t^3 + 2t + 4)/30$,
    $$\kappa_m = 2t^2 + 4t + 5 = 8\cos^2(2\pi m / 30) + 8\cos(2\pi m / 30) + 5 = 9 + 8\cos(2\pi m / 30) + 4\cos(4\pi m / 30),$$
    with minimal polynomial $P_{38}(\kappa) = \kappa^4 - 34\kappa^3 + 336\kappa^2 - 1294\kappa + 1711$ (constant term $1711 = 29 \times 59$), discriminant $373{,}248{,}000 = 2^{12} \cdot 3^6 \cdot 5^3 = (8640(2\varphi - 1))^2 / 5 \cdot 5 = 8640^2 \cdot 5$, so Galois group $\mathbb{Z}_4$ over $\mathbb{Q}$ and unique quadratic subfield $\mathbb{Q}(\varphi)$.
  - **Factorization over $\mathbb{Q}(\varphi)$:**
    $$P_{38}(\kappa) = \bigl(\kappa^2 - (6\varphi + 14)\kappa + 18\varphi + 37\bigr)\bigl(\kappa^2 + (6\varphi - 20)\kappa - 18\varphi + 55\bigr).$$
    The quadratic discriminants in $\mathbb{Z}[\varphi]$ are $132\varphi + 84 = 4 \cdot 3 \cdot \varphi^4 (\varphi + 2)$ and $216 - 132\varphi = 4 \cdot 3 \cdot \varphi^{-4} (3 - \varphi)$ (both of norm $720$), where $\varphi + 2$ and $3 - \varphi$ are the `E9/E4` factors! Thus the exact four roots are:
    $$\kappa_{1,11} = 3\varphi + 7 \pm \varphi^2 \sqrt{3(\varphi + 2)} \quad (\approx 20.47936,\; 3.22884),$$
    $$\kappa_{7,13} = 10 - 3\varphi \pm \varphi^{-2} \sqrt{3(3 - \varphi)} \quad (\approx 5.92364,\; 4.36816).$$
  - **In $\cos(2\pi m/30)$ and $\varphi$:** Using $s_m = t^3 - 3t = 2\cos(\pi m / 5)$ ($s_m = \varphi$ for $m \in \{1, 11\}$ and $1 - \varphi$ for $m \in \{7, 13\}$), $\kappa_m$ is linear in $\cos(2\pi m / 30)$ over $\mathbb{Q}(\varphi)$:
    $$\kappa_m = (7 + 2s_m) + 4(1 + s_m)\cos(2\pi m / 30).$$
    Specifically, for $m = 1, 11$: $(2\varphi + 7) + 4\varphi^2 \cos(2\pi m / 30)$; for $m = 7, 13$: $(9 - 2\varphi) + 4(2 - \varphi)\cos(2\pi m / 30)$.
  - **Why `E38` resists a one-line rational-cosine form:** Because $\mathbb{Q}(\cos(2\pi/30))$ has degree $4 > 2$ and $\kappa_m$ is genuinely quadratic in $t$ ($2t^2 + 4t + 5$), needing either the second harmonic $\cos(4\pi m / 30)$ over $\mathbb{Q}$, the $\mathbb{Q}(\varphi)$-dependent coefficient $s_m$, or a nested square root over $\mathbb{Q}(\varphi)$ ($\sqrt{3(\varphi+2)}$ and $\sqrt{3(3-\varphi)}$).

### 3. Why no single closed linear formula in $(k, h, m)$ covers all mirrors, and where $E_8$ breaks uniformity
**STRUCTURE.** For every $E_k$ ($k = 4 \dots 8$, $r = k - 3$, arm lengths $(2, 1, r-1)$ off node 4), the eigenvector ratios on the long arm give $u_{\text{end}}(m) / u_{\text{hub}}(m) = \sin(\pi m / h) / \sin(r\pi m / h)$, and removing node $k$ gives $u_{\text{end}}(m)^2 = P_{E_{k-1}}(\lambda_m) / P_{E_k}'(\lambda_m)$ with the uniform tree recurrence $P_{E_k}(x) = x P_{E_{k-1}}(x) - P_{E_{k-2}}(x)$ ($k \ge 5$). Substituting into $\kappa_m$ gives the **exact universal hub formula**:
$$\kappa_m = 1 + \frac{h \, u_{\text{hub}}(m)^2}{2 \sin^2((k - 3)\pi m / h)}.$$
Evaluating both factors modulo the $\Phi_h$ minimal polynomial of $t = 2\cos(2\pi m / h)$ pins down the break:
- $k=4$ ($r=1, h=5$): $h u_{\text{hub}}^2 = (t+3)/2$, $2\sin^2(\pi m/5) = 1 - t/2 \implies \kappa_m = t + 3$ (degree 1 in $t$).
- $k=5$ ($r=2, h=8$): $h u_{\text{hub}}^2 = t+2$, $2\sin^2(2\pi m/8) = 1$ (constant) $\implies \kappa_m = t + 3$ (degree 1).
- $k=6$ ($r=3, h=12$): $h u_{\text{hub}}^2 = t+3$, $2\sin^2(3\pi m/12) = 1$ (constant) $\implies \kappa_m = t + 4$ (degree 1).
- $k=7$ ($r=4, h=18$): $h u_{\text{hub}}^2 = t^2 + t + 1$ (**already degree 2**), $2\sin^2(4\pi m/18) = (t^2 - t)/2$ (non-constant, cancels $t^2 + t + 1$ in $\mathbb{Q}[t]/\langle t^3 - 3t - 1 \rangle$) $\implies \kappa_m = 2t + 5$ (collapses back to degree 1).
- $k=8$ ($r=5, h=30$): $h u_{\text{hub}}^2 = t^2 + 2t + 2$ (degree 2), $2\sin^2(5\pi m/30) = 1/2$ (**constant** because $5/30 = 1/6$) $\implies \kappa_m = 1 + 2(t^2 + 2t + 2) = 2t^2 + 4t + 5$ (degree 2; no cancellation).

**READING:** The arithmetic collapse to a linear cosine form $A + B\cos(2\pi m / h)$ in `E9..E25` is a low-degree coincidence of $\mathbb{Q}(\cos(2\pi / h))$ (degree $\le 2$ for $h = 5, 8, 12$, plus the accidental divisibility $(t^2 - t) \mid (t^2 + t + 1)$ at $h = 18$). The universal object is the hub-weight formula $\kappa_m = 1 + h u_{\text{hub}}(m)^2 / (2\sin^2((k-3)\pi m / h))$, and at $E_8$ the two halves of the formula split along the $\mathbb{Q}(\varphi)$ subfield of $\mathbb{Q}(\cos(\pi/15))$ via $\kappa_{E9} \in \{\varphi + 2, 3 - \varphi\}$.

## Slips
In developing `run.py`: (1) `Poly.is_squarefree` and `sp.is_square` do not exist in the installed `sympy` (`is_sqf` and `sp.integer_nthroot` used instead); (2) an overly strict assertion in Part 4 assumed `num_hub == +-charpoly(A_k)`, whereas secondary eigenvalues with $v_{\text{hub}} = 0$ ($x = 0$ for $k = 5, 7$, $x^2 - 1$ for $k = 6$) factor out, so `num_hub` divides `charpoly(A_k)`; (3) an early reduction at $k=4$ reduced modulo `x^2 - x - 1` (not even in $x$), silently misconverting an odd-degree term; fixed by reducing modulo the even $\Phi_h$ polynomial and asserting evenness in `even_x_to_t`. All assertions passed in the final clean run.

## Limits and what was not done
Computed exactly in `sympy`, not proven in Lean. Only standard and bipartite reflection orders were tested for $G_k^{-1} G$ (though $\kappa_m$ via $A_k$ depends only on the undirected diagram $E_k$). The polynomial values of $h \, u_{\text{hub}}(m)^2$ ($\frac{t+3}{2}, t+2, t+3, t^2+t+1, t^2+2t+2$) were verified case-by-case modulo each minimal polynomial rather than derived as one rational function of $(k, h, t)$.

## New relative to which record
- Relative to `CRY-1759` (run 1997): upgrades the 10-digit numerical check of $\kappa_m$ to exact algebraic identities over $\mathbb{Q}[t]/\langle \min_t \rangle$ and $\mathbb{Z}[\varphi]$, proves exact agreement of `charpoly(Gk^-1 G)` between standard and bipartite orders, finds the exact closed cosine/$\varphi$ forms of `E25` and `E38` (including the appearance of the `E9` factors $\varphi + 2$ and $3 - \varphi$ inside `E38`'s nested radicals), and pinpoints the algebraic mechanism breaking linear-in-cosine uniformity at $E_8$.
- Relative to `CRY-1753`, `CRY-299`, `CRY-328`: explains the arithmetic structure behind the pocket determinants ($5, 14^2, 26^2, 3\cdot 73^2, 1711^2$) via the norm of $\kappa_m$.

## Next computation
Test whether the $\mathbb{Q}(\varphi)$ split of `E38`'s $\Phi_{30}$ pocket ($\kappa_{1,11}$ vs $\kappa_{7,13}$, carrying $\varphi+2$ vs $3-\varphi$) separates the 240 roots, the four copies, or the returned link forms $(T, m^2)$ of `CRY-1759` inside `E38`'s 8-dimensional pocket.
