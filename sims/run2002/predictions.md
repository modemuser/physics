# Predictions for Run 2002: Lead D (Generation beside colour at E13)

Closed before writing or running `run.py`.
Searched first: `.venv/bin/python scripts/registry.py find E13 period 8 generation`, `.venv/bin/python scripts/seen.py E13 generation colour`, `.venv/bin/python scripts/registry.py find Coxeter order blind roots`, `.venv/bin/python scripts/seen.py Coxeter order E13 blind`, and inspected `CRY-1734`, `CRY-1735`, `CRY-1757`, `CRY-1761`, `sims/run1994/`, `sims/run1972/`, `sims/run1998/`.

## D1. Period-8 bits at E13 across reflection orders (`c`, `c'`, `b`, `lit`, `bip`)

1. **Gram and lattice structure:** All Coxeter elements of the tree $E_{13}$ are conjugate in $W(E_{13})$, so in all five orders the period-8 pocket $V_8 = E_{13} \cap \ker\Phi_8(T)$ will be positive definite of rank 4, det 196, shortest norm 4, with 8 shortest vectors forming a single orbit under $\pm T$, and will satisfy the same two-term Parseval energy rule.
2. **`c'` vs `b`:** `c' = STD + [13,12,11,10]` and `b = [13,12,11,10] + STD` are conjugate by $s_{10}s_{11}s_{12}s_{13}$, which fixes $E_8$ pointwise. Therefore `c'` and `b` MUST give the exact same set of four $E_8$-forms $\{\pm e_t\}$ up to sign and cyclic shift of $t$.
3. **`c` vs `c'`, `b`:** Since $s_{10}$ does not commute with $s_9$, I do NOT know whether `c` gives the exact same $E_8$-projection as `c'` and `b` (as happened for $\mu^2$ in `run1998`) or a different one, nor whether the exact shape "`g_0, g_1` have $(p_3, p_1)$ beside $(c_6-c_7, c_7-c_8)$" holds identically in `c'` and `b`.
4. **`lit` and `bip`:** Because their $E_8$ part is not the standard tick $W_{\rm std}$, I predict that the specific `g_0, g_1` shape ("$(p_3, p_1)$ beside $(c_6-c_7, c_7-c_8)$" with $g_3$ blind to generation) will **fail / depend on the order** in `lit` and `bip`. I do not know beforehand whether `lit` and `bip` still have one form blind to generation, or what rank their $(e_0..e_3)$ have on $\text{span}(\alpha_7, \alpha_8, \theta)$ and on $\text{span}(\alpha_1, \alpha_3)$, or whether the multiset of $|P_8 a|^2$ over the 240 roots is preserved in `lit` and `bip`.

## D2. Sets of matter roots whose period-8 bits are free of `c_6, c_7, c_8`

1. In order `c`, the $(c_6, c_7, c_8)$-contribution to $(g_0, g_1, g_2, g_3)$ is $(-c_6+c_7, -c_7+c_8, -c_8, 0)$, which is an invertible linear map of $(c_6, c_7, c_8)$. Equivalently, the period-8 bits of a vector $v$ are invariant under the generation reflections $s_{\alpha_7}, s_{\alpha_8}, s_\theta$ iff $(c_6, c_7, c_8) = (0, 0, 0)$ on $v$ (i.e. $v \in D_5$).
2. **Are they sets of three generations?** **No.** In the older labels, all 128 matter roots have $c_6 \in \{\pm 1, \pm 3\}$ (always odd). Therefore NO odd-sized set of matter roots (in particular, **no single root and no triple**) can have $c_6 = 0$, hence NO triple of matter roots has $(c_6, c_7, c_8) = (0, 0, 0)$ (unless in some other order `lit`/`bip` the rank of $P_8$ on $(\alpha_7, \alpha_8, \theta)$ drops below 3, which I do not expect).
3. **Which small sets ARE free of `c_6, c_7, c_8`?**
   - **Pairs:** pairs $(r_1, r_2)$ with opposite copies $(+k, -k)$ for $k \in \{1, 2, 3, 4\}$ (any kind and colour, matter + antimatter of the same copy).
   - **Quadruples (positive copies only):** sets of **four** roots, one from each of the four generations $(1, 2, 3, 4)$ (because $(1,0,0)+(1,1,0)+(1,1,1)+(-3,-2,-1) = (0,0,0)$), of any kinds/colours. (With antiparticles included, also pairs of pairs $(+k_1,-k_1,+k_2,-k_2)$ and $(-1,-2,-3,-4)$.)
4. **Their `E12` frames and `m^2`:** Because each of the four copies has one of the four cyclic turns of $(-3/2, -1/2, 1/2, 3/2)$ as its spatial part (`CRY-1735`), the summed `E12` frame of ANY quadruple $(1, 2, 3, 4)$ (in the direct `frame(r)` alignment) will have **zero spatial part** (pure time $v = (T/4)w$, hence $m^2 = (3/4) T^2 \ge 0$, time-like whenever $T \neq 0$, zero when $T = 0$). Same for pairs $(+k, -k)$: zero spatial part, $m^2 = (3/4) T^2 \ge 0$. I do not know beforehand the exact counts of $T = 0$ (zero frame) vs $T \neq 0$, nor the exact values of $k_+$ (at $E_{12}$ or $E_{13}$) for these sets, except that $k_+$ will also be free of $(c_6, c_7, c_8)$.

## D3. Label-free characterization of the 6 blind roots at E13

1. From `CRY-1757`, there are 6 roots with $P_8 a = 0$ in order `c`, forming 3 mutually orthogonal opposite pairs, i.e., a **$3 A_1$** root subsystem of $E_8$ (rank 3).
2. Their storeys (largest nonzero simple-root index) are **6, 7, 8** (one opposite pair at each of storeys 6, 7, 8).
3. I do NOT know beforehand:
   - whether `lit` and `bip` also have 6 blind roots (or a different count, since conjugation in $W(E_{13})$ moves $E_8$);
   - their exact Cartan inner products with $\theta$, the day vector $b$, the period-2 vector $u_2$, or the simple roots $\alpha_1 \dots \alpha_8$;
   - their exact $(E, Q)$ classes, $W$-orbit periods, ring-of-five / ring-of-three / ring-of-two decompositions, or whether the 3 pairs are uniquely singled out among all $3 A_1$ subsystems of $E_8$ by tick + storey properties.
