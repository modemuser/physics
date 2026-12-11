# Run 1999: Lead A — reflection-order conjugacy, $\mu^2$ vs $E_{12}$ frames, identifying $R$, and exact algebra of the half-turn ladder

Exact arithmetic throughout: integer matrices, $\mathbb{Q}(\lambda_n)$ modulo the Salem polynomial, $\mathbb{Z}[x]$, and `Fraction`; `mpmath` (70 dps) for display and pre-screens only. `src/python/physics/` strictly read-only. Reused `storey`, `Field`, `analyse`, `compute`, `exact_turns`, `BYOLD`, `ORB5`, `FR` from `sims/run1998/run.py`. Storeys $n = 12, 13, 14, 18, 25, 38$; both labellings carried (older labels `physics.labels.old_label` and tick's own five places `1, 2, 3, 4, X` via `physics.labels.tick_frame_label`). Runtime 68.57 s (`out.txt`: 282 lines).

## Searched first
- `.venv/bin/python scripts/registry.py find "reflection order"`, `"reversal"`, `"mu^2"`, and `.venv/bin/python scripts/seen.py` on the same words; read `SPINE-INDEX.md` under *The stretch above the stack*; verified `ls sims/run1999` free.
- On file: `CRY-1760` ($k_+$ and $e^c$ ladder), `CRY-1761` (run 1998: $k_-$, $\mu^2$, $y$, $R$ in order `c`, half-turn ladder, H fails), `CRY-1734` ($E_{12}$ frames $m^2 = \tfrac{3}{4} T^2 - |s|^2$), `CRY-1742` (pentagon reflection $(1\ 4)(2\ 3)$), `CRY-1744` (frame rapidities).
- Not on file: whether reflection orders conjugate inside $W(E_8) \times W(A_{n-9})$, how $\mu^2$ compares with $E_{12}$'s frame $m^2$, the exact Weyl-group identity of $R$, and the algebraic origin of the half-turn ladder and the universal 156 whole/half-turn roots.

## Tested
1. **Part 1 (A3):** Constructive source/sink tree conjugator `find_conjugator_flips` on the $E_n$ diagram rooted at node 9 (never flipping node 9) from `c` to every tested order (`c'`, `b`, `lit`, `bip`, `rev_all`, `rev_std`, `mix1`, `mix2`, all 8 chain orientations `chain_000..111` and interleaved orders at $E_{12}$; `chain_alt` at $E_{13}, E_{14}$; `lit`, `bip`, `rev_all` at $E_{18}, E_{25}, E_{38}$). Tested exact invariance of $\mu^2_{c'}(a) = \mu^2_c(g_8^{-1}a)$, $k_{+,c'}(a)/k_{+,c'}(b) = k_{+,c}(g_8^{-1}a)/k_{+,c}(g_8^{-1}b)$, $y_{\mathrm{sym}, c'}(a) = y_{\mathrm{sym}, c}(g_8^{-1}a)$, and the $e^c$ ladder on $g_8(e^c)$. Tested all 256 orientations of $E_9$ (`physics.tick.all_orders()`) for stabilization of $D_5$ and the older-label copies.
2. **Part 2 (A2):** Functional dependence and sign confusion between $\mu^2(a)$ and $E_{12}$ frame $m^2(a) = \tfrac{3}{4} T^2 - |s|^2$ (plus $T$, $(T, |s|^2)$, and full frame) on all 240 roots and the 128 matter roots. Storey scan of $\mu^2$ across $n = 12, 13, 14, 18, 25, 38$, checking root-by-root sign flips and breakdown by root storey $s = 1..8$.
3. **Part 3 (A4):** Exact $8 \times 8$ matrix $R$ in $W(E_8)$ from `g_t(Ra) = g_{1-t}(a)`: $\det R$, $\mathrm{tr}\,R$, eigenspaces $V_\pm$, $R W R = W^{-1}$, $R\theta$, $R C_4 R$, fixed/anti-fixed subsystems $R_\pm$, action on the 5 places `{1, 2, 3, 4, X}` and $E_{12}$ frames, and exact relation to $g_8$ and $g_L$ of $c_n \to c_n^{-1}$.
4. **Part 4:** Exact check of $R a = \varepsilon W^m a$ across all 240 roots; $\mathbb{Z}[x]$ check of $B_{Ra}(x) = x^{29} B_a(1/x)$, palindromicity ($x^K B_a(1/x) = \pm B_a(x)$), zero-wrap cut gaps, and divisibility by $x^3 - x - 1$ and $x^3 + x^2 - 1$ against the exact whole/half-turn roots at $n = 12, 13, 14, 18, 25, 38$. Exact bit polynomials, factorisations, rational ratios $B_2(x)/B_1(x)$ and $B_3(x)/B_2(x)$, and $s_7, s_8, +\alpha_7, +\alpha_8, C_4$ shifts for the 6 half-turn ladder states and all 240 roots.

## Results — STRUCTURE (exact)

### 1. Reflection-order conjugacy (A3)
- **Every Coxeter order $c'$ on $E_n$ conjugates to $c$ inside $W(E_8) \times W(A_{n-9})$ without moving node 9:**
  $$c' = (g_8 g_L)\, c\, (g_8 g_L)^{-1}, \qquad g_8 \in W(E_8),\ g_L \in W(A_{n-9}),$$
  verified on every tested order at $n = 12, 13, 14, 18, 25, 38$ (0 failures; $g_8$ fixes all links, $g_L$ fixes $E_8$).
- **Exact root-by-root transformation in $\mathbb{Q}(\lambda_n)$:** Across all tested orders and storeys:
  $$\mu^2_{c'}(a) = \mu^2_c(g_8^{-1}a), \qquad \frac{k_{+,c'}(a)}{k_{+,c'}(b)} = \frac{k_{+,c}(g_8^{-1}a)}{k_{+,c}(g_8^{-1}b)}, \qquad y_{\mathrm{sym}, c'}(a) = y_{\mathrm{sym}, c}(g_8^{-1}a).$$
  - Whenever $g_8 = I_8$ (all 8 link-chain orientations, `c'`, `b`, interleaved link orders, `chain_alt`), every root keeps the **exact same** $\mu^2$, $y_{\mathrm{sym}}$, and $k_+$ ratios.
  - Whenever $g_8 \neq I_8$ (`lit`, `bip`, `rev_all`, `rev_std`, `mix1`, `mix2`), reading the tick's $e^c$ in $g_8(e^c)$ restores the **exact** $(0, -1, -2, -3, -4)$-turn ladder and constant $\mu^2$ in every order.
- **256 orientations of $E_9$ (pure $E_8$ conjugators $g_8$ from `STD`):** 1 has $g_8 = I_8$; **32** stabilize the 40-root $D_5$ and preserve copies $1..4$ as sets (32 permute them); only **1** (`STD` itself) preserves all older labels pointwise.

### 2. $\mu^2(a)$ vs $E_{12}$ frame $m^2(a)$, and storey scan (A2)
- *(Sign reminder: $\mu^2 < 0$ is time-like in signature $(n-1, 1)$, whereas $E_{12}$ frame $m^2 = \tfrac{3}{4}T^2 - |s|^2 > 0$ is time-like.)*
- **Neither is a function of the other** at $E_{12}$: on all 240 roots (and on the 128 matter roots), $\mu^2$ is not determined by $m^2$, $T$, $(T, |s|^2)$, or even the full frame $(f_0, f_1, f_2, f_3)$ (0 of 10 $(T, |s|^2)$ matter classes have a single $\mu^2$; 32 of 80 matter frames do); conversely $m^2$ and $T$ are not determined by $\mu^2$.
- **Sign confusion at $E_{12}$ (240 roots):** `('mu2<0(TL)', 'm2>0(TL)')`: 70, `('mu2<0(TL)', 'm2<0(SL)')`: 40, `('mu2<0(TL)', 'f=0(zero)')`: 2, `('mu2>0(SL)', 'm2>0(TL)')`: 112, `('mu2>0(SL)', 'm2<0(SL)')`: 16. On 128 matter roots: `(TL, TL): 38`, `(TL, SL): 24`, `(SL, TL): 58`, `(SL, SL): 8`.
- **Storey scan (order `c`):** $E_{12}, E_{13}, E_{14}, E_{18}, E_{25}, E_{38}$ all have **112 time-like / 128 space-like** roots (`distinct` = 32, 33, 35, 36, 36, 36; $\min\mu^2$ from $-1.3773$ to $-1.7123$; $\max\mu^2$ from $1.0162$ to $0.8235$; $y$-width = $n + 2$ turns).
- **Zero sign flips across storeys:** **0 of 240 roots** change the sign of $\mu^2(a)$ across $n \in \{12, 13, 14, 18, 25, 38\}$. By root storey $s = 1..8$, time-like/space-like counts are `0/2, 0/2, 0/4, 0/12, 2/18, 8/24, 24/30, 78/36`.

### 3. Identifying the reversal $R \in W(E_8)$ (A4)
- $R$ (`s = 1, eps = +1`) is an $E_8$ Weyl involution ($R^2 = I_8$, $R^T C_8 R = C_8$) with $\det R = +1$, $\mathrm{tr}\, R = 0$, $\dim V_+ = 4$, $\dim V_- = 4$, satisfying:
  $$R W R = W^{-1}, \qquad R\theta = W^{-1}\theta = (-2,-3,-4,-5,-4,-3,-2,-1).$$
- **Fixed / anti-fixed root subsystems:** $R_+ = \{a : Ra = a\}$ (8 roots) and $R_- = \{a : Ra = -a\}$ (8 roots) each have Gram matrix $2 I_4$, i.e. **$A_1^4$**.
- **Action on the 5 places `{1, 2, 3, 4, X}` (tick's labels):** On all 200 placed roots (100 single-place, 100 pair-place), both $R$ and $-R$ act as the fixed pentagon reflection **$(2\ X)(3\ 4)$ fixing $1$** (conjugate to CRY-1742's $(1\ 4)(2\ 3)$ fixing $X$, which is in the same conjugacy class of $S_5$).
- **Action on $C_4$ and $E_{12}$ frames:** $R C_4 R \neq C_4^{\pm 1}$, and neither $R$ nor $-R$ acts as a signed permutation of $E_{12}$ frames (`0` matches; $R$ leaves $T$ unchanged on 26/240 and negated on 12/240; $m^2$ unchanged on 28/240).
- **Exact link to $c_n \to c_n^{-1}$ (`rev_all`):** At $n = 12, 13, 14$, the conjugator $g = g_8 g_L$ from $c_n$ to $c_n^{-1}$ satisfies
  $$g_8 = -R \quad (g_8^{-1} R = -I_8), \qquad g_n(u_+) = \alpha\, u_- \ \text{with } |\alpha| = \lambda_n^{n-9}\ (\alpha = 2.0062, 2.6897, 3.6208),$$
  matching $c_0 = k_+(Ra)/k_-(a) = -\lambda_n^{-(n-9)}$ to $10^{-69}$.

### 4. Exact algebra of the universal 156 roots & the 6 half-turn ladder states
- **Every root is $R$-reversed in its $W$-orbit:** All **240 of 240** roots satisfy $R a = \varepsilon W^m a$ for some $(m, \varepsilon)$ (180 with $>1$ hit because of shorter $W$-orbits). Equivalently, in $\mathbb{Z}[x]$ on all 240 roots:
  $$B_{Ra}(x) = x^{29} B_a(1/x).$$
- **Exact classification of the 156 universal whole/half-turn roots:**
  1. **96 palindromic / anti-palindromic bit polynomials:** $x^K B_a(1/x) = \pm B_a(x)$ in $\mathbb{Z}[x]$ (equivalently, $R a = \pm W^m a$ shifts the thirty bits without crossing the cut at $t = 1$). On all 96 roots at every $n \in \{12,13,14,18,25,38\}$,
     $$y_{\mathrm{sym}}(a) = \frac{K - 29}{2} \ \text{turns},$$
     independent of $n$.
  2. **60 plastic-divisible roots:** 30 roots have $(x^3 - x - 1) \mid B_a(x)$ and 30 have its reciprocal $(x^3 + x^2 - 1) \mid B_a(x)$ (disjoint). At $E_{14}, E_{18}, E_{25}, E_{38}$, the **exact** whole/half-turn roots are **156 = 96 + 60** with 0 exceptions! At $E_{12}$ there are 8 additional non-plastic exact roots (`164 = 96 + 60 + 8`; none with $B_a(\zeta_3)=0$), and at $E_{13}$ 52 additional (`208 = 96 + 60 + 52`; 24 with $B_a(-1) = 0$).
- **The 6 half-turn ladder states (`d(0,-1)`, `e`, `e^c`, `nu^c`, `u(1,0)`, `u^c(-1,0)`):**
  - Across **all 16 older states**, $s_7(\text{copy }1) = \text{copy }2$ (diff $\alpha_7$) and $s_8(\text{copy }2) = \text{copy }3$ (diff $\alpha_8$).
  - Copies 1, 2, 3 of `d(0,-1)`, `e`, `u^c(-1,0)` lie in the 96 palindromic set ($y_{\mathrm{sym}}$ at $E_{12}$: `1, 1/2, 0`; `0, -1/2, -1`; `1/2, 0, -1/2`); copies 1, 2, 3 of `e^c`, `nu^c`, `u(1,0)` lie in the 30 reciprocal-plastic set $(x^3+x^2-1) \mid B_a(x)$ ($y_{\mathrm{sym}}$ at $E_{12}$: `11/2, 5, 9/2`; `5, 9/2, 4`; `6, 11/2, 5`).
  - For all 12 steps (`copy 1 -> 2 -> 3` on the 6 states), the exact ratio of bit polynomials $\rho(x) = B_{i+1}(x)/B_i(x) \in \mathbb{Q}(x)$ cancels the shared higher-degree factors and satisfies identically in $\mathbb{Q}(x)$:
    $$\frac{\rho(x)}{\rho(1/x)} = \frac{1}{x},$$
    for instance $\rho(x) = \frac{x+1}{x}$ (`nu^c` $1\to 2$), $\frac{x^2+x+1}{x^2+x}$ (`nu^c` $2\to 3$, `e^c` $1\to 2$), $\frac{x^3+x^2+x+1}{x^3+x^2+x}$ (`e^c` $2\to 3$, `u(1,0)` $1\to 2$), $\frac{x^4+x^3+x^2+x+1}{x^4+x^3+x^2+x}$ (`u(1,0)` $2\to 3$). Since $\rho(\lambda_n)/\rho(\lambda_n^{-1}) = \lambda_n^{-1}$ identically in $n$, $y(\text{copy }i+1) - y(\text{copy }i) = -\tfrac{1}{2}\ln\lambda_n$ at **every** storey $E_n$.
  - Across all 240 roots at $E_{12}$ (`c`): $s_7$ shifts $y$ by $\pm\tfrac{1}{2}$ turn on $14+14=28$ roots (0 on 128, non-exact on 60); $s_8$ shifts $y$ by $\pm\tfrac{1}{2}$ turn on $16+16=32$ roots (0 on 128, non-exact on 60).

## Predictions: what held and what FAILED
- **Held:** 1a–1d (`W(E8) x W(A_{n-9})` conjugacy without node 9, exact transformations of $\mu^2, y_{\mathrm{sym}}, k_+$, restoration of $e^c$ ladder, 32 of 256 $E_9$ orientations stabilizing $D_5$); 2a–2d (no functional dependence between $\mu^2$ and $m^2$, sign mismatch, 112/128 at $E_{18}, E_{25}$, 0 sign flips across all 6 storeys); 3a–3b, 3d ($R W R = W^{-1}$, $R\theta = W^{-1}\theta$, $\det R = +1$, $\mathrm{tr}\, R = 0$, $R_\pm = A_1^4$, $g_8 = -R$ and $|\alpha| = \lambda_n^{n-9}$); 4b (exact rational $\rho(x)/\rho(1/x) = 1/x$, $s_7/s_8$ copy steps).
- **FAILED plainly:**
  1. **Part 4a ($R a = \pm W^m a$ count):** I predicted $R a = \pm W^m a$ would hold only on the ~156 universal whole/half-turn roots. Instead it holds on **all 240 of 240 roots**. What actually cuts 240 down to 156 is whether $B_a(x)$ is palindromic in $\mathbb{Z}[x]$ (96 roots, zero wrap across $t=1$) or divisible by $x^3 - x - 1$ / $x^3 + x^2 - 1$ (60 roots); and at $E_{12}, E_{13}$, the extra non-plastic roots (8 and 52) are NOT simply zeroes of $\Phi_3$ (0/8) or $\Phi_8$ (0/52) — only 24/52 at $E_{13}$ vanish at $x=-1$.
  2. **Part 3c ($R$ on $E_{12}$ frames):** I predicted $R$ reverses or permutes the four link day sums (`E12` frames). Instead $R$ does NOT act as a signed permutation of $E_{12}$ frames at all (0 matches; $R C_4 R \neq C_4^{\pm 1}$), because $R$ is the reversal of the $E_9$ tick $W$, not of $E_{12}$'s turn $C_4$.

## Slips, limits, new relative to
- **Slips:** Three script bugs caught and fixed before the final run (`ec_5` sign filter, `old_partition` KeyError, and `exact_roots[r]` KeyError when `orbit_match` hit 240/240 roots); the final run (`68.57 s`) completed cleanly with exit code 0.
- **Limits:** Tested 20+ orders at $E_{12}$ and key orders up to $E_{38}$, not all $n!$ orders; the 8 extra roots at $E_{12}$ and 28 non-$(x+1)$ extras at $E_{13}$ are exact in $\mathbb{Q}(\lambda_n)$ via Salem-ideal cancellation without vanishing at the cyclotomic roots alone; not in Lean.
- **New relative to:** `CRY-1761` (proves order-conjugacy inside $W(E_8)\times W(A_{n-9})$, invariance of $\mu^2, y_{\mathrm{sym}}, k_+$ ratios under $g_8$, and restoration of the $e^c$ ladder; identifies $R$ as an $A_1^4$ $E_8$ involution with $R W R = W^{-1}$ and $g_8 = -R$ for $c_n \to c_n^{-1}$; explains the 156 universal whole/half-turn roots as 96 palindromic + 60 plastic/reciprocal-plastic roots, and explains the 6 half-turn ladder states via $\rho(x)/\rho(1/x) = 1/x$ under $s_7, s_8$); `CRY-1734`/`CRY-1744` ($\mu^2$ and $m^2_{\rm frame}$ are independent invariants; $R$ is tick reversal, not $C_4$ frame reversal); `CRY-1742` ($R$ induces $(2\ X)(3\ 4)$ fixing $1$ on the 5 places, conjugate to $(1\ 4)(2\ 3)$).

## READING (interpretation, separate from STRUCTURE)
Every root's thirty bits are reversed inside its own tick orbit by $R = -g_8$, and changing the reflection order only conjugates the machine inside $W(E_8) \times W(A_{n-9})$ without moving the modem node 9 — so $e^c$'s one-turn-a-storey ladder is invariant once carried along by $g_8$, whereas the older labels depend on a fixed choice of $D_5$. The 6 half-turn ladder states happen because $s_7$ and $s_8$ multiply their bit polynomials by simple palindromic quotients shifted by $1/x$.

## Next
Check what algebraic identity of $\mathbb{Q}(\lambda_n)$ explains the remaining 8 exact roots at $E_{12}$ and 28 at $E_{13}$ (likely $\rho(x) B_{Ra}(x) \equiv \pm x^k B_a(x) \pmod{S_n(x)}$ without dividing $B_a$ at the cyclotomic factor), and integrate Leads B–E (`run2000`–`run2003`) for the mass-generation mechanism.
