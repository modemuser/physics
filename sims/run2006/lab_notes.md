# Run 2006: Do the exact mirror factors kappa go down to E1, and how do repeated returns up to E39 behave?

**Question.** Our question: *"If the exact mirror factors $\kappa$ go up to $E_{38}$, do they go down to $E_1$ too?"* Specifically: (1) compute exact Coxeter polynomials of $E_1 \dots E_{15}$ and every return storey $N \le 39$ for $k = 1 \dots 8$ (including connected $A_2 = \{1,3\}$ vs disconnected $E_2 = \{1,2\} = A_1 \times A_1$); (2) test the low-storey pockets ($k = 1, 2, 3, 4$) and repeated returns $N = k + jh \le 39$ for the $(u, 0, w)$ cut on node $k+1$, the exact Gram ratio $G_k^{-1} G$, and the $j$-th return formula $\kappa_m(j) = 1 + j \, h \, u_{\text{end}}(m)^2 / (2\sin^2(\pi m / h))$; (3) produce a complete summary table from $E_1$ up to $E_{39}$, writing $\sqrt{5}$ as $\varphi$ ($\varphi^2 = \varphi + 1$).

**Searched first.**
- `.venv/bin/python scripts/registry.py find mirror kappa pocket` (43 records) and `.venv/bin/python scripts/seen.py mirror kappa`.
- `.venv/bin/python scripts/registry.py find Coxeter polynomial cyclotomic return` and `.venv/bin/python scripts/seen.py Coxeter E1 E2 E3`.
- Inspected `SPINE-INDEX.md` (`HL-47: The turn above E8`, key `turn-above-e8`), `registry/headlines.json`, `sims/run1997/run.py`, `sims/run2004/run.py`, and `src/python/physics/spacetime.py`.
- On file: `CRY-1753` (run 1991: cyclotomic divisors $\Phi_h$ at $n \equiv k \pmod h$ for $n = 8 \dots 70$), `CRY-1759` (run 1997: first-return pockets at $N = 9, 13, 18, 25, 38$, split $(u,0,w)$ on node $k+1$, numerical 10-digit check of $\kappa_m$), `CRY-1766` (run 2004: exact algebraic expressions for $\kappa_m$ at $E_9 \dots E_{38}$ and why $E_{38}$ breaks cosine-linearity). Not on file: Coxeter polynomials below $E_8$, pockets at $k = 1, 2$ and $A_2 = \{1,3\}$, or repeated returns $N = k + jh$ ($j \ge 2$) up to $E_{39}$.

**Predicted** (`sims/run2006/predictions.md`, written before `run.py`).
Predicted all Coxeter factorizations $E_1 \dots E_{15}$ and divisors up to $E_{39}$; predicted that for prefix $E_1 = \{1\}$ the $(u,0,w)$ cut at node $2$ breaks (since $\ker \Phi_2(c_N)$ vanishes on $\{1,3,4\}$ and lives on $\{2\} + \{5 \dots N\}$), while $E_2 = \{1,2\}$ never returns for $3 \le N \le 39$; predicted that connected $A_2 = \{1,3\}$ cuts on $\{2,4\}$ at $N = 3 + 3j'$, that $E_3 = A_2 \times A_1$ and $E_4 \dots E_8$ cut cleanly on node $k+1$ at every return $N = k + jh \le 39$, and that $\kappa_m(j) = 1 + j(\kappa_m(1) - 1)$ holds identically for every $j$.

**Tested** (`sims/run2006/run.py`, 100% exact `sympy` rationals, integer matrices, cyclotomic polynomials, and $\mathbb{Z}[\varphi]$; `out.txt` 258 lines, `results.json`).
Every matrix, polynomial, Gram ratio, and rank was computed in **both** `standard` order (`4,2,3,5,1,6,7,8,9,...`) and `bipartite` order.
- **Labels:** All objects (`charpoly(c_N)`, zero nodes, `Gk^-1 G`, $\kappa_m$) are label-free properties of the undirected diagram $E_N$ (`physics.spacetime.cartan`) and prefix node numbering $1 \dots k$, identical in `standard` and `bipartite` reflection orders.

---

## Failed predictions first

1. **None of the explicit predictions in `predictions.md` failed** — every Coxeter polynomial, zero-node set, rank, $(u, 0, w)$ split result, and exact $\kappa_m(j)$ assertion matched the predictions.
2. **Naive downward extrapolation of the $(u,0,w)$ cut FAILS at $E_1$ and $E_2$ (plainly reported):**
   - For prefix $E_1 = \{1\}$ ($h = 2$), although $\Phi_2 \mid \operatorname{charpoly}(c_N)$ at every odd $N \in \{3, 5, \dots, 39\}$, the pocket $P = \ker \Phi_2(c_N)$ **does not** cut at node $k+1 = 2$ and **does not** live on $E_1$: `zero_nodes = [1, 3, 4, 6, ...]` for all odd $N \ge 5$ (and `[1, 3]` at $N = 3$). Node $1$ is identically $0$ on $P$, so $R_1 = 0$, $G_1 = 0$ is singular, and $\kappa$ is **undefined** on prefix $E_1 = \{1\}$.
   - For prefix $E_2 = \{1, 2\} = A_1 \times A_1$, $\operatorname{charpoly}(c_2) = \Phi_2^2$, which **never** divides $\operatorname{charpoly}(c_N)$ for any $3 \le N \le 39$ (in fact $\Phi_2$ never divides $\operatorname{charpoly}(c_N)$ at any even $N \ge 4$). Thus $E_2$ has **no** returning pockets at all.

---

## Results (STRUCTURE first, READING after)

### 1. STRUCTURE: Coxeter polynomials of $E_1 \dots E_{15}$ and all returns $N \le 39$
Both `standard` and `bipartite` orders yield identical characteristic polynomials:
- Connected $A_2 = \{1, 3\}$: $\Phi_3$ ($h = 3$).
- $E_1 = \{1\} = A_1$: $\Phi_2$ ($h = 2$).
- $E_2 = \{1,2\} = A_1 \times A_1$: $\Phi_2^2$.
- $E_3 = \{1,2,3\} = A_2 \times A_1$: $\Phi_2 \Phi_3$ ($h = 6$).
- $E_4 = A_4$: $\Phi_5$ ($h = 5$).
- $E_5 = D_5$: $\Phi_2 \Phi_8$ ($h = 8$).
- $E_6$: $\Phi_3 \Phi_{12}$ ($h = 12$).
- $E_7$: $\Phi_2 \Phi_{18}$ ($h = 18$).
- $E_8$: $\Phi_{30}$ ($h = 30$).
- $E_9$: $\Phi_1^2 \Phi_2 \Phi_3 \Phi_5$.
- $E_{10}$: $x^{10} + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1$ (Lehmer's polynomial; no cyclotomics).
- $E_{11}$: $\Phi_2 (x^{10} - x^7 - x^5 - x^3 + 1)$.
- $E_{12}$: $\Phi_3 (x^{10} - x^8 - x^5 - x^2 + 1)$.
- $E_{13}$: $\Phi_2 \Phi_8 (x^8 - x^5 - x^4 - x^3 + 1)$.
- $E_{14}$: $\Phi_5 (x^{10} - x^8 - x^7 + x^5 - x^3 - x^2 + 1)$.
- $E_{15}$: $\Phi_2 \Phi_3 (x^{12} - x^{11} - x^7 + x^6 - x^5 - x + 1)$.

**All return storeys $N \le 39$ where $\Phi_h \mid \operatorname{charpoly}(c_N)$:**
- $E_1 = \{1\}$ ($\Phi_2$): $N \in \{1, 2, 3, 5, 7, 9, \dots, 39\}$ (all odd $N \ge 1$, plus $N = 2$).
- $E_2 = \{1,2\}$ ($\Phi_2^2$): $N = 2$ only.
- $A_2 = \{1,3\}$ ($\Phi_3$): $N \in \{3, 6, 9, 12, \dots, 39\}$ ($N \equiv 0 \pmod 3$, NOT $2 \pmod 3$).
- $E_3 = A_2 \times A_1$ ($\Phi_2 \Phi_3$): $N \in \{3, 9, 15, 21, 27, 33, 39\}$ ($N \equiv 3 \pmod 6$).
- $E_4 = A_4$ ($\Phi_5$): $N \in \{4, 9, 14, 19, 24, 29, 34, 39\}$ ($N \equiv 4 \pmod 5$).
- $E_5 = D_5$ ($\Phi_8$, and $\Phi_2 \Phi_8$): $N \in \{5, 13, 21, 29, 37\}$ ($N \equiv 5 \pmod 8$).
- $E_6$ ($\Phi_{12}$, and $\Phi_3 \Phi_{12}$): $N \in \{6, 18, 30\}$ ($N \equiv 6 \pmod{12}$).
- $E_7$ ($\Phi_{18}$, and $\Phi_2 \Phi_{18}$): $N \in \{7, 25\}$ ($N \equiv 7 \pmod{18}$).
- $E_8$ ($\Phi_{30}$): $N \in \{8, 38\}$ ($N \equiv 8 \pmod{30}$).
No other cyclotomic factor appears anywhere in $1 \le N \le 39$.

### 2. STRUCTURE: Low-storey pockets ($k = 1, 2, 3$) and repeated returns ($N = k + jh \le 39$)
- **Why $E_1 = \{1\}$ breaks and where $\Phi_2$ actually lives:** Because node $2$ connects only to hub node $4$ (not node $1$), for every odd $N \ge 5$ the 1D pocket $\ker \Phi_2(c_N)$ vanishes on $\{1, 3, 4, 6, \dots, N-1\}$ and lives on $A_1 = \{2\}$ plus $\{5, 7, \dots, N\}$. On prefix $E_1 = \{1\}$, $G_1 = 0$ (singular). Restricted instead to the short-arm leaf $A_1 = \{2\}$ (zero hub $4$), it cuts cleanly at node $4$ and gives $\kappa = (N - 1)/2 = 1 + j'$ for $N = 3 + 2j'$ ($j' = 0, 1, \dots \implies \kappa = 1, 2, 3, 4, 5, 6, 7$ at $N = 3, 5, 7, 9, 11, 13, 15$).
- **Why $A_2 = \{1, 3\}$ jumps from $k = 2$ to $N \equiv 0 \pmod 3$:** Because $\lambda = \pm 1$ is not an eigenvalue of $A_1 = \{2\}$, $\ker \Phi_3(c_N)$ vanishes on **both** node $2$ and node $4$ (plus $7, 10, \dots$), leaving $A_2 = \{1, 3\}$ plus $j'$ copies of $A_2$ on $\{5 \dots N\}$ ($N = 3 + 3j'$, $j' = 1 \dots 12$), giving $\kappa = 1 + j'$ ($2, 3, 4, 5, 6$ at $N = 6, 9, 12, 15, 18$).
- **Why $\kappa_m(j) = 1 + j \, h \, u_{\text{end}}(m)^2 / (2\sin^2(\pi m / h)) = 1 + j(\kappa_m(1) - 1)$ holds identically for $j = 1, 2, \dots$:** Whenever the $(u, 0, w)$ cut holds on node $k+1$ (every $k = 3 \dots 8$ return $N = k + jh \le 39$, as well as $A_1 = \{2\}$, $A_2 = \{1,3\}$, and the sub-pockets $E_5/\Phi_2$, $E_6/\Phi_3$, $E_7/\Phi_2$), the tail $A_{jh-1}$ eigenvector vanishes at **every** multiple of $h$ past node $k+1$, i.e. `zero_nodes` includes $\{k + 1 + rh : r = 0, \dots, j-1\}$. That slices the tail into $j$ identical segments of length $h-1$, multiplying the tail Gram contribution by $j$ while leaving $\langle u, u \rangle$ fixed. In every case checked ($N \le 39$), `charpoly(Gk^-1 G)` is identical in `standard` and `bipartite` orders and matches $\kappa_m(j) = 1 + j(\kappa_m(1) - 1)$ identically.

### 3. Complete summary table from $E_1$ up to $E_{39}$

| Subdiagram | $h$ | $j$ | $N = k + jh \le 39$ | Split $(u,0,w)$ holds? | Exact $\kappa$ (with $\sqrt{5}$ written via $\varphi$, $\varphi^2 = \varphi + 1$) |
|---|---:|---:|---|---|---|
| $E_1 = \{1\}$ | $2$ | $1 \dots 19$ | $3,5,7,\dots,39$ | **NO** (breaks: $u_1 = 0$; zero $\{1,3,4,6,\dots\}$) | Undefined on $\{1\}$ ($G_1 = 0$). On $A_1=\{2\}$ ($N = 3+2j'$, zero hub $4$): $\kappa = 1 + j'$ ($1,2,3,4,5,6,7$ at $N=3\dots 15$). |
| $E_2 = \{1,2\}$ | $2$ | — | none ($3 \le N \le 39$) | **NO** ($\Phi_2^2$ absent for $N \ge 3$) | None. |
| $A_2 = \{1,3\}$ | $3$ | $j' = 1 \dots 12$ | $6,9,12,\dots,39$ ($3+3j'$) | Cuts on $\{2,4\}$ (not node $3$) | $\kappa = 1 + j'$ ($2,3,4,5,6,\dots$ at $N = 6,9,12,15,18,\dots$). |
| $E_3 = A_2 \times A_1$ | $6$ | $1 \dots 6$ | $9, 15, 21, 27, 33, 39$ | **YES** (zero node $4, 10, \dots$) | $\Phi_3$: $1 + 2j$ ($3,5,7,9,11,13$); $\Phi_2$: $1 + 3j$ ($4,7,10,13,16,19$). |
| $E_4 = A_4$ | $5$ | $1$ | $9$ | **YES** (zero $5$) | $\varphi + 2$ ($m=1,4$), $3 - \varphi$ ($m=2,3$) [$\kappa^2 - 5\kappa + 5 = 0$] |
| $E_4 = A_4$ | $5$ | $2$ | $14$ | **YES** (zero $5,10$) | $2\varphi + 3$, $5 - 2\varphi$ [$\kappa^2 - 8\kappa + 11 = 0$] |
| $E_4 = A_4$ | $5$ | $3$ | $19$ | **YES** (zero $5,10,15$) | $3\varphi + 4$, $7 - 3\varphi$ [$\kappa^2 - 11\kappa + 19 = 0$] |
| $E_4 = A_4$ | $5$ | $4$ | $24$ | **YES** (zero $5,10,15,20$) | $4\varphi + 5$, $9 - 4\varphi$ [$\kappa^2 - 14\kappa + 29 = 0$] |
| $E_4 = A_4$ | $5$ | $5$ | $29$ | **YES** (zero $5\dots 25$) | $5\varphi + 6$, $11 - 5\varphi$ [$\kappa^2 - 17\kappa + 41 = 0$] |
| $E_4 = A_4$ | $5$ | $6$ | $34$ | **YES** (zero $5\dots 30$) | $6\varphi + 7$, $13 - 6\varphi$ [$\kappa^2 - 20\kappa + 55 = 0$] |
| $E_4 = A_4$ | $5$ | $7$ | $39$ | **YES** (zero $5\dots 35$) | $7\varphi + 8$, $15 - 7\varphi$ [$\kappa^2 - 23\kappa + 71 = 0$] |
| $E_5 = D_5$ | $8$ | $1 \dots 4$ | $13, 21, 29, 37$ | **YES** (zero $6, 14, \dots$) | $\Phi_8$: $(2j+1) \pm j\sqrt{2}$ [$\kappa^2 - (4j+2)\kappa + (2j^2+4j+1)=0$]; $\Phi_2$: $1+2j$ ($3,5,7,9$). |
| $E_6$ | $12$ | $1, 2$ | $18, 30$ | **YES** (zero $7, 19$) | $\Phi_{12}$: $(3j+1) \pm j\sqrt{3}$ [$\kappa^2 - (6j+2)\kappa + (6j^2+6j+1)=0$]; $\Phi_3$: $1+2j$ ($3,5$). |
| $E_7$ | $18$ | $1$ | $25$ | **YES** (zero $8$) | $\Phi_{18}$: $5 + 4\cos(2\pi m/18)$ [$\kappa^3 - 15\kappa^2 + 63\kappa - 73 = 0$]; $\Phi_2$: $4$. |
| $E_8$ | $30$ | $1$ | $38$ | **YES** (zero $9$) | $\Phi_{30}$: $3\varphi + 7 \pm \varphi^2\sqrt{3(\varphi+2)}$ ($m=1,11$), $10 - 3\varphi \pm \varphi^{-2}\sqrt{3(3-\varphi)}$ ($m=7,13$). |

*(Sub-pockets checked as well: $E_5/\Phi_2$ at $N=7,9,11,13$ gives $1+j'/2 = 3/2, 2, 5/2, 3$; $E_6/\Phi_3$ at $N=9,12,15,18$ gives $1+j'/2 = 3/2, 2, 5/2, 3$; $E_7/\Phi_2$ at $N=9,11,13$ gives $1+j'/3 = 4/3, 5/3, 2$.)*

### 4. READING
The exact mirror factors $\kappa$ go down cleanly to $E_3 = A_2 \times A_1$ (the first storey whose next node $4$ is the trivalent hub), **not** to the prefixes $E_1 = \{1\}$ or $E_2 = \{1, 2\}$! Below $E_3$, the mirror ladder only exists on the hub's short arms as connected components ($A_1 = \{2\}$ for $\Phi_2$, $A_2 = \{1, 3\}$ for $\Phi_3$, cutting at hub $4$), not on the $1 \dots k$ prefixes. Upward from $E_3$ to $E_8$ and across every repeated return $N = k + jh \le 39$, the periodic zero nodes $k + 1 + rh$ scale $\kappa_m(j) - 1$ linearly with $j$.

---

## Slips and Limits
- **Slips:** None in the final script; all assertions passed in one clean run.
- **Limits:** Computed in `sympy` up to $N = 39$ in `standard` and `bipartite` reflection orders; not proved in Lean (though the periodic zero-node proof on $A_{jh-1}$ is elementary). Did not test how the 240 roots of $E_8$ project onto the $j \ge 2$ repeated returns ($N = 14, 15, 19, 21, \dots, 39$).

## New relative to which record
- Relative to `CRY-1753` (run 1991): extends exact Coxeter factorizations down to $E_1 \dots E_7$ and identifies the $E_2 = \{1,2\}$ absence and $A_2 = \{1,3\}$ vs $E_3$ shift.
- Relative to `CRY-1759` (run 1997) and `CRY-1766` (run 2004): proves where the $(u, 0, w)$ pocket cut breaks below $E_3$ ($E_1 = \{1\}$ singular, $E_2 = \{1,2\}$ absent) and extends the exact $\kappa_m(j) = 1 + j(\kappa_m(1) - 1)$ law to all repeated returns $N = k + jh \le 39$ (including $E_4$ through $j=7$ at $E_{39}$).

## Next computation
Test whether the $\mathbb{Q}(\varphi)$ split at $E_{38}$ ($\kappa_{1,11}$ vs $\kappa_{7,13}$, carrying the $E_9$ factors $\varphi + 2$ and $3 - \varphi$) or the repeated returns $N = k + jh$ ($j \ge 2$, e.g. $E_{14}$, $E_{15}$, $E_{21}$, $E_{30}$, $E_{39}$) separate the 240 roots or change the link forms $(T, m^2)$ of `CRY-1759`.
