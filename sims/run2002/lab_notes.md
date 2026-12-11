# Run 2002: Lead D — Generation beside colour at E13 (D1, D2, D3)

Exact arithmetic throughout (integers, `Fraction`, `sympy`, and integer polynomials in $\mathbb Q(\lambda_n)$ modulo the Salem factor; `mpmath` 70 dps only for display). `src/python/physics/` strictly read-only. Reused `storey`, `orders`, `short_basis`, `Field`, `salem_kplus_setup` from `sims/run1994/run.py` and `sims/run1998/run.py`, and `physics.frame` (`CRY-1734`, `CRY-1735`).
Labelling stated for every claim: older labels (`physics.labels.old_label`, generations as copies $1..4$ and $-1..-4$, colour $(p_1, p_3)$ on nodes 1, 3), tick's own labels (`physics.labels.tick_frame_label`, places $1, 2, 3, 4, X$), or label-free (Cartan inner products, simple-root coordinates, storey $s = \max\{k : c_k \neq 0\}$, tick $W$). No measured value used.

## Searched first

- `.venv/bin/python scripts/registry.py find E13 period 8 generation` and `.venv/bin/python scripts/seen.py E13 generation colour`
- `.venv/bin/python scripts/registry.py find Coxeter order blind roots` and `.venv/bin/python scripts/seen.py Coxeter order E13 blind`
- Inspected `CRY-1734`, `CRY-1735`, `CRY-1757`, `CRY-1760`, `CRY-1761`, `sims/run1994/`, `sims/run1972/`, `sims/run1998/`, and `SPINE-INDEX.md`.
- On file and built on: `CRY-1757` (E13's period-8 lattice $V_8$, det 196, generator $x_0$ of norm 4, forms $g_0..g_3$ in order `c`, 6 blind roots), `CRY-1734` / `CRY-1735` (colourless sets vs colour-free E12 frames; D5 of one generation moves frames only along time; 4 generations share spatial parts turning $(-3/2,-1/2,1/2,3/2)$), `CRY-1760` / `CRY-1761` ($k_+$ formula in $\mathbb Q(\lambda_n)$ and 5 reflection orders `c`, `c'`, `b`, `lit`, `bip`).
- Not on file: whether `CRY-1757`'s `g_0, g_1` shape survives other reflection orders; small generation-free sets at E13; label-free characterization of the 6 blind roots.

## Tested

1. **D1:** E13 period-8 lattice $V_8 = E_{13} \cap \ker\Phi_8(T)$, shortest-vector generator $x_0$, $E_8$-parts $e_0..e_3$, and forms $g_t(a) = \langle a, e_t \rangle$ in older labels $(Y, T_3, p_1, p_3, B-L, c_6, c_7, c_8)$ and tick's labels across `c`, `c'`, `b`, `lit`, `bip`, plus all 48 orders `STD + perm(10..13)` and `perm(10..13) + STD`.
2. **D2:** Rank of the generation matrix $M_{\rm gen}$ on $(c_6, c_7, c_8)$ in all 5 orders; exhaustive search of all matter-root subsets of sizes 1 (128), 2 (8,128), 3 (341,376) and all copy-valid size-4 subsets (65,536 positive-copy quadruples $(1,2,3,4)$) whose period-8 bits are free of $(c_6, c_7, c_8)$ (plus size-3/4 check for total period-8 bits $= 0$ in order `c`). Their E12 frames (`physics.frame.frame`), spatial parts, $m^2$, and $k_+$ at E12 and E13.
3. **D3:** Label-free geometry of the 6 blind roots ($P_8 a = 0$) in `c` and across all 5 orders: Gram matrix, orthogonal complement in $E_8$, simple-root equations, storeys, Cartan pairings with $\alpha_k, \theta, b, u_2, \omega_4$, tick bit strings, $(E, Q)$, $W$-orbits and $W^6$-orbits, and uniqueness filters over all 37,800 $3A_1$ subsystems of $E_8$.

## Predicted (closed in `predictions.md` before `run.py`)

- **D1:** `c'` and `b` give the same $\{\pm e_t\}$ up to shift/sign; uncertain whether `c` agrees with `c'`, `b`; `lit` and `bip` break the `g_0, g_1` colour-plus-generation shape.
- **D2:** No single matter root and no triple has $(c_6, c_7, c_8) = (0, 0, 0)$ (since $c_6$ is always odd); generation-free sets are pairs $(+k, -k)$ and quadruples $(1, 2, 3, 4)$ (plus pairs of pairs and $(-1,-2,-3,-4)$), all with zero spatial part in their E12 frame and $m^2 = \frac{3}{4} T^2 \ge 0$.
- **D3:** The 6 blind roots form $3A_1$ at storeys $6, 7, 8$; tick properties, inner products, and whether `lit`/`bip` also have 6 blind roots left open.

### Failed or unexpected vs predictions

- **D1 (`c` vs `c'`, `b` and `lit`):** Unexpectedly, **all 48 orders** with the standard tick (`STD + perm(10..13)` and `perm(10..13) + STD`, including `c`, `c'`, `b`) give the **exact same** $E_8$-parts $\{\pm e_0, \pm e_1, \pm e_2, \pm e_3\}$ up to cyclic shift and sign! Furthermore, **`lit` DOES preserve the `g_0, g_1` colour-beside-generation shape** (with `p_3, p_1` swapped against `c_7-c_8, c_6-c_7` and `g_2` free of $(c_6, c_7, c_8)$), even though `lit` has a different 4-space in $E_8$; ONLY `bip` breaks that shape (putting `g_1 = p_1` purely colour and mixing `c_6-c_7`, `c_7-c_8` into `g_2, g_3` with $Y, T_3, B-L$).
- **D3 (blind count across orders & tick structure):** Unexpectedly, ALL five orders (`c`, `c'`, `b`, `lit`, `bip`) have **6 blind roots** forming **$3A_1$** at **storeys 6, 7, 8**, and in every order the 3 positive blind roots are **three consecutive steps** in a single **15-element orbit** of that order's $E_8$-part $W_{\rm order}$! (Also `|P_8 a|^2` and bit-energy multisets are identical across all 5 orders.)

## Results — STRUCTURE (mathematics of E13 and E8)

### D1: Period-8 bits across reflection orders (older labels and tick's labels)

- **Order-invariant across all 5 orders (`c`, `c'`, `b`, `lit`, `bip`):**
  - $V_8 = E_{13} \cap \ker\Phi_8(T)$ has Gram det 196, shortest norm 4, 8 shortest vectors in one $\pm T$-orbit.
  - Three of $e_0..e_3$ split as $(|\text{gen}|^2, |D_5|^2) = (2, 2)$ and **exactly one** splits as $(0, 2)$ (blind to generation $A_3 = \text{span}(\alpha_7, \alpha_8, \theta)$).
  - $\text{rank}(M_{\rm gen}) = 3$ on $(c_6, c_7, c_8)$ and $\text{rank}(M_{\rm col}) = 2$ on $(p_1, p_3)$ in all 5 orders.
  - The multiset of $|P_8 a|^2$ (13 values), the energy multiset $\sum_{t<4} g_t^2 \in \{0:6,\ 2:118,\ 4:48,\ 6:66,\ 8:2\}$, and the 6 blind roots ($3A_1$ at storeys 6, 7, 8) are identical in all 5 orders.
- **Standard-tick block (`c`, `c'`, `b`, and all 48 `STD`+chain permutations):** All 48 give the **identical** set $\{\pm e_0, \pm e_1, \pm e_2, \pm e_3\}$ up to cyclic shift and sign. In `c`:
  $$g_0 = -p_3 - c_6 + c_7,\quad g_1 = -p_1 - c_7 + c_8,\quad g_2 = -Y - T_3 + \tfrac23 p_1 + \tfrac13 p_3 - c_8,\quad g_3 = Y + T_3 - \tfrac13 p_1 - \tfrac23 p_3 - (B - L).$$
  In `c'` and `b`, $(g_0, g_1, g_2, g_3)_{\rm c'} = (g_1, g_2, g_3, -g_0)_{\rm c}$. In tick's labels, $e^c$ has energy 2 at all 5 places in `c`, `c'`, `b`.
- **Linear descending order `lit` (`[13..1]`):** Different 4-space in $E_8$, yet the same separation shape holds:
  $$g_0 = p_3 - c_7 + c_8,\quad g_1 = p_1 - c_6 + c_7,\quad g_2 = -Y + T_3 - \tfrac23 p_1 - \tfrac13 p_3 + (B-L),\quad g_3 = Y - T_3 + \tfrac13 p_1 + \tfrac23 p_3 + c_8.$$
  Tick's $e^c$ has energies $\{2, 2, 2, 6, 6\}$ over the 5 places.
- **Bipartite order `bip`:** Different 4-space and **breaks** `CRY-1757`'s pairing:
  $$g_0 = -p_1 - p_3 - c_8,\quad g_1 = p_1,\quad g_2 = -Y - T_3 - \tfrac13 p_1 + \tfrac13 p_3 + c_7 - c_8,\quad g_3 = Y + T_3 - \tfrac13 p_1 - \tfrac23 p_3 - (B-L) + c_6 - c_7.$$
  Here $g_1 = p_1$ is pure colour (generation-free), and $(c_6-c_7, c_7-c_8)$ sit in $g_3, g_2$ with $(Y, T_3, B-L)$. Tick's $e^c$ has energies $\{2, 4, 2, 6, 6\}$.
- **Conclusion for D1:** That the 4 period-8 bits span all 3 generation directions and both colour directions, with 3 forms of split $(2,2)$ and 1 of $(0,2)$, is **structure** (survives all 5 orders). The specific pairing `g_0, g_1 = colour beside generation` with `g_3` carrying $(Y, T_3, B-L)$ holds for all 48 standard-tick orders and `lit`, but **depends on the reflection order** because it fails in `bip`.

### D2: Generation-free sets of matter roots (older labels)

- Since $\text{rank}(M_{\rm gen}) = 3$ and $\text{rank}(g_t \text{ on } \alpha_7, \alpha_8, \theta) = 3$ in **all 5 orders**, a set $S$ has period-8 bits free of $(c_6, c_7, c_8)$ (equivalently, invariant under $W(A_3) = \langle s_{\alpha_7}, s_{\alpha_8}, s_\theta \rangle$) **iff** $\sum_{r \in S} (c_6, c_7, c_8)(r) = (0, 0, 0)$ (same sets in all 5 orders).
- **Are they sets of three generations?** **No.** Every one of the 128 matter roots has $c_6 \in \{\pm 1, \pm 3\}$ (odd), so any odd-sized set has odd $\sum c_6 \neq 0$: **0 of 128 singles** and **0 of 341,376 triples** are free of $(c_6, c_7, c_8)$. (In order `c` specifically, 2,870 triples of 128 matter roots — 330 positive-copy — have total period-8 bits $g_0..g_3 = 0$ by cancellation against $D_5$ charges, mostly $(1,2,4)$, $(1,3,4)$, $(2,3,4)$, 81 each.)
- **Small sets free of $(c_6, c_7, c_8)$:**
  - **Size 2 (pairs):** 1,024 pairs among the 128 matter roots (0 among 64 positive-copy roots): one from copy $+k$ and one from copy $-k$ ($k = 1..4$, 256 pairs each). All 1,024 have zero E12 spatial part ($v = \frac{T}{4}w$, $m^2 = \frac{3}{4} T^2 \ge 0$: 112 with $m^2 = 0$, 912 time-like up to $m^2 = 972$). Exactly the 64 opposite pairs $(r, -r)$ have $k_+ = 0$ at E13(`c`).
  - **Size 4 (quadruples):** Among positive-copy matter roots, **exclusively** the $16^4 = 65,536$ quadruples with **one root from each of the four copies $(1, 2, 3, 4)$** (any kinds/colours). (With antiparticles, also $(-1,-2,-3,-4)$ and $(+k_1,-k_1,+k_2,-k_2)$.)
  - **E12 frames and $m^2$ of all 65,536 $(1, 2, 3, 4)$ quadruples:** Every one of the 65,536 has **zero spatial part** in its direct E12 frame ($v = \frac{T}{4}w$, pure time), because the four copies' spatial parts sum to zero; hence $m^2 = \frac{3}{4} T^2 \ge 0$ (5,076 with $T = 0, m^2 = 0$; 60,460 time-like up to $T = \pm 72, m^2 = 3888$). Colourless $(1,2,3,4)$ quadruples number 5,536 (960 with $m^2 = 0$); 1,296 quadruples have $g_0..g_3 = 0$ in order `c`.
  - **The 16 same-state $(1, 2, 3, 4)$ quadruples:** Sum lies in $D_5$ (e.g. $4e \mapsto (2,1,4,6,3,0,0,0)$, norm 20). Their E12 frames, $m^2$, period-8 bits in `c`, and $k_+$ (at E12 `c` and E13 `c`, `lit`) are tabulated in `out.txt` and `results.json` (e.g. `e`: $T=72, m^2=3888, g=(0,0,4,0), k_+({\rm E13c})=0.3713932$; `e^c`: $T=-56, m^2=2352, g=(0,0,-4,0), k_+=-0.2714211$; `nu`: $T=24, m^2=432, g=(0,0,0,4), k_+=0.0229518$; `nu^c`: $T=-40, m^2=1200, g=(0,0,0,-4), k_+=-0.1229239$).

### D3: Label-free characterization of the 6 blind roots at E13

- In order `c` (and `c'`, `b`), the 6 roots with $P_8 r = 0$ are $\pm r_1, \pm r_2, \pm r_3$:
  $$r_1 = (0,0,0,1,1,1,0,0)\ [s=6],\quad r_2 = (0,1,1,2,1,1,1,0)\ [s=7],\quad r_3 = (1,1,2,3,2,1,1,1)\ [s=8].$$
- **Subsystem and orthogonal complement:** They are mutually orthogonal ($\langle r_i, r_j \rangle = 2\delta_{ij}$), forming a **$3A_1$** root subsystem of $E_8$. Their orthogonal complement in $E_8$ has rank 5 and 26 roots with Cartan type **$D_4 \oplus A_1$**. They are ALL the $E_8$ roots in the 4-dimensional subspace $\{e_0..e_3\}^\perp$:
  $$c_1 = c_8,\quad c_2 = -c_5 + c_6 + c_7 + c_8,\quad c_3 = c_7 + c_8,\quad c_4 = c_6 + c_7 + c_8.$$
- **Tick and storey properties (label-free, `Wstd`):**
  - Storeys: **6, 7, 8** (one pair each); $\langle r_i, \omega_4 \rangle = 1, 2, 3$; $\langle r_i, \theta \rangle = 0, 0, 1$.
  - For all three: $(E, Q) = (18, 12)$, day sum $\langle r_i, b \rangle = 4$, $\langle r_i, u_2 \rangle = 0$ (zero on the ring of 2), squared ring parts $(1,2,3,5) = (8/15, 0, 2/3, 4/5)$, $W$-period $= 15$.
  - **All three positive roots lie in ONE 15-element $W$-orbit** (their negatives in the opposite 15-element $W$-orbit) as **three consecutive ticks**: $W r_3 = r_2$ and $W r_2 = r_1$ (and sit in 3 distinct $W^6$-orbits).
  - Uniqueness among the 37,800 $3A_1$ subsystems of $E_8$: 4,080 have storeys $(6,7,8)$; 44 also have $(E,Q)=(18,12)$; 8 also lie in a single $W$-orbit; and only **2** of all 37,800 are 3 consecutive $W$-steps with storeys $(6,7,8)$ and $\langle r, u_2 \rangle = 0$ (namely $(r_3, r_2, r_1)$ and $(r_2, r_1, W r_1)$), distinguished by $\ker P_8$.
- **Across all 5 orders:** `c`, `c'`, `b`, `lit`, `bip` ALL have 6 blind roots forming $3A_1$ at storeys $(6,7,8)$, and in every order the 3 positive blind roots are 3 consecutive steps in a single 15-element orbit of that order's $E_8$-part $W_{\rm order}$.

## READING (interpretation, separate from STRUCTURE)

- At E12, colour is $SU(3)$ so colour-free combinations are triples; at E13 in the older labels, generation sits in $SU(4)$ (copies $1..4$) so generation-free matter combinations are pairs $(+k,-k)$ and **quadruples** $(1,2,3,4)$, NOT triples. When all four generations are combined, their spatial parts cancel to pure time on the E12 links.
- The `g_0, g_1` parallel between colour and generation is a property of orders that preserve the linear chain order (`c, c', b, lit`), not of the bipartite order `bip`.

## Slips, limits, new relative to, next

- **Slips:** One runtime `KeyError` on `eq_of[r]` in a first pass of D3's uniqueness filter (fixed `R` to `pos_R`); no math slip.
- **Limits:** Tested the 5 standard orders `c, c', b, lit, bip` plus all 48 `STD`+chain orders (not all 256 tick orders on E8); size-4 subsets with mixed particle/antiparticle signs $(+k_1,-k_1,+k_2,-k_2)$ were checked on spatial part only, not full $65536$-style table; not in Lean.
- **New relative to:** `CRY-1757` (proves which parts of `CRY-1757` are order-invariant vs order-dependent across `c, c', b, lit, bip` and all 48 `STD`+chain orders; enumerates generation-free matter pairs and 4-generation quadruples with E12 frames, $m^2$, $k_+$; gives the label-free $3A_1$ consecutive-tick characterization of the 6 blind roots) and `CRY-1734`/`CRY-1735` (contrasts E12 colourless triples with E13 4-generation quadruples whose E12 spatial parts cancel to zero).
- **Next computation:** Test whether the 4-spaces $\text{span}(e_0..e_3) \subset E_8$ of `c`, `lit`, and `bip` are conjugate in $W(E_8)$ (explaining why `|P_8 a|^2` multisets and the $3A_1$ blind count 6 are identical across all 5 orders) and what happens to `g_t` across all 256 orientations of the E9 diagram.
