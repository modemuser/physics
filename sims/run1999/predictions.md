# Predictions for Run 1999 (closed before running)

## Searched first
- `.venv/bin/python scripts/registry.py find "reflection order"`, `"reversal"`, `"mu^2"`, and `.venv/bin/python scripts/seen.py` on the same terms; checked `SPINE-INDEX.md` under *The stretch above the stack*, and `ls sims/run1999` (free).
- On file: `CRY-1760` ($k_+$ and $e^c$ ladder), `CRY-1761` (run 1998: $k_-$, $\mu^2$, $y$, $R$ in order `c`, half-turn ladder, H fails), `CRY-1734` ($E_{12}$ frame $m^2 = \tfrac{3}{4} T^2 - |s|^2$), `CRY-1742` (pentagon reflection $(1\ 4)(2\ 3)$), `CRY-1744` (frame rapidities).
- Not on file: whether reflection orders conjugate inside $W(E_8) \times W(A_{n-9})$, how $\mu^2$ compares with $E_{12}$'s frame $m^2$, the exact Weyl-group identity of $R$, and the algebraic origin of the half-turn ladder.

## Part 1 (A3): Reflection orders and $W(E_8) \times W(A_{n-9})$ conjugacy
- **1a.** Every Coxeter reflection order $c'$ on the tree $E_n$ is conjugate to $c$ by an element $g_8 g_L \in W(E_8) \times W(A_{n-9})$ (without reflecting across node 9), so $c' = (g_8 g_L)\, c\, (g_8 g_L)^{-1}$.
- **1b.** Whenever $g_8 = 1$ (same $E_8$ tick orientation, any link orientation or interleaving of commuting link reflections), $\mu^2(a)$, $y_{\mathrm{sym}}(a)$, and all ratios $k_+(a)/k_+(b)$ are identically invariant root by root across all 240 roots. For general $c'$, $\mu^2_{c'}(a) = \mu^2_c(g_8^{-1} a)$, $y_{\mathrm{sym}, c'}(a) = y_{\mathrm{sym}, c}(g_8^{-1} a)$, and $k_{+, c'}(a)/k_{+, c'}(b) = k_{+, c}(g_8^{-1} a)/k_{+, c}(g_8^{-1} b)$.
- **1c.** In any order $c'$, the $e^c$ ladder (1 turn per storey, constant $\mu^2$) is restored identically when read in the $g_8$-transformed tick labels $g_8(\text{ec})$.
- **1d.** Almost all nontrivial $g_8$ among the 256 orientations of $E_9$ move the older labels (do not preserve the $D_5$ root set or the four-copy partition); I do not know whether any nontrivial $g_8$ stabilizes them.

## Part 2 (A2): $\mu^2(a)$ against $E_{12}$ frame $m^2(a)$, and storeys $n = 12, 13, 14, 18, 25, 38$
- **2a.** At $E_{12}$, neither $\mu^2(a)$ nor $m^2(a) = \tfrac{3}{4} T^2 - |s|^2$ is a function of the other, nor is $\mu^2$ a function of $T$, $(T, |s|^2)$, or the full frame $(f_0, f_1, f_2, f_3)$.
- **2b.** Their time-like/space-like signs disagree root by root (112 time-like for $\mu^2 < 0$ vs 182 time-like for frame $m^2 > 0$).
- **2c.** Across $n = 12, 13, 14, 18, 25, 38$ (order `c`), the 112 time-like / 128 space-like split holds at $E_{18}$ and $E_{25}$ as well, with ~32–36 distinct $\mu^2$ values and $y$ width $n + 2$ turns.
- **2d.** No individual root flips the sign of $\mu^2(a)$ across $n = 12, 13, 14, 18, 25, 38$.

## Part 3 (A4): Identifying the reversal $R \in W(E_8)$
- **3a.** $R$ (from `s = 1, eps = +1`) is a linear isometry and involution in $W(E_8)$ satisfying $R W R = W^{-1}$ and $R \theta = \pm W^{-1} \theta$.
- **3b.** $R$ has eigenvalues $(+1)^4, (-1)^4$, $\det R = +1$, $\mathrm{tr}\, R = 0$. The 8 roots with $R a = a$ and 8 roots with $R a = -a$ each form a rank-4 orthogonal subsystem $A_1^4$ (or possibly $A_2 + A_1$; guessing $A_1^4$).
- **3c.** On the tick's five places $\{1, 2, 3, 4, X\}$, $R$ acts as a fixed reflection of the pentagon (conjugate to CRY-1742's $(1\ 4)(2\ 3)$ fixing one place); on $E_{12}$ frames, $R$ reverses or permutes the four link day sums (related to CRY-1744's $U \to 1/U$ / $T \to -T$).
- **3d.** Up to a power of $W$ (and sign), $R$ equals $g_8$ for the conjugation from $c_n$ to $c_n^{-1}$ (`rev_all`), and the shift $y(Ra) + y(a) = -(n-9)\ln\lambda_n$ comes directly from the link conjugator $g_L$.

## Part 4: Exact algebra of the half-turn ladder & universal whole/half-turn roots
- **4a.** The universal 156 whole/half-turn roots are those with $R a = \varepsilon W^m a$ for some $m \in \{0,\dots,29\}$ and $\varepsilon \in \{+1, -1\}$, giving a palindrome/anti-palindrome symmetry of the bit polynomial $B_a(x)$ independent of $n$, with $y_{\mathrm{sym}}(a)$ an exact half-integer determined by $m$; any extra exact whole/half-turn roots at $E_{12}$ (164) and $E_{13}$ (208) come from the extra cyclotomic factors ($\Phi_3$, $\Phi_2 \Phi_8$).
- **4b.** For the 6 half-turn ladder states (`e`, `e^c`, `nu^c`, `u(1,0)`, `u^c(-1,0)`, `d(0,-1)`), copies 1, 2, 3 lie in the $R a = \pm W^m a$ set with consecutive $m$-shifts of 1 (half-turn per copy), and their bit polynomials factor over $\mathbb{Z}[x]$ with exact rational ratio $\rho(x) = B_{\mathrm{copy}\,2}(x)/B_{\mathrm{copy}\,1}(x)$ satisfying $\rho(x)/\rho(1/x) = \pm x^{-1}$. Adding/reflecting by $\alpha_7, \alpha_8$ shifts $y$ by $\pm \tfrac{1}{2}$ turn on a clean subset of roots including these 6 states.
