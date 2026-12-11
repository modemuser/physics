# run2252: Anatomy of the 4:1:1 cigar under Pi5 and tests of Candidates (a), (b), (c)

## Search summary (before predictions)

- `CRY-1836` (`run2155`) constructs $\Phi_5 : M \to P_{V_4}(\Lambda_{E_8})$ as a lattice bijection keeping $q_5 = -5|P_1|^2 + 3|P_2|^2 + |P_3|^2$ so that the five weights of the still $A_4$ ($c_1, c_2, c_3$ in the $b/15 - w_k$ plane and $c_4, c_5 = -b/10 \pm u_2/2$) are all null and $n_1, n_2, n_3, n_4 \mapsto c_1, c_2, c_3, -c_4$ carry $M$'s Gram $n_i \cdot n_j = -1 + \delta_{ij}$. It also constructs $\Phi_Z$ ($q_Z = (-1/15, 1, 1)$, index $3$ in the still $A_4$) and $\Phi_\tau$ ($q_\tau = (-45/2, 1/6, 1)$), plus the 4-parameter intertwiner families for $g_5, g_Z, g_\tau$.
- `CRY-1895` (`run2165`) compares Frame (T) (time along $\tau = n_1 + n_2 + n_3 + n_4 = \frac{3}{10} b - \frac{1}{2} u_2$, space = BCC lattice $A_3^*$) against Frame (B) (time along $b$, space = hexagonal prism $A_2^* + \mathbb{Z} u_2/2$, ratio $c_2/c_3 = 3$ under $q_5$).
- `CRY-NEW-6` (`run2248`) and `CRY-NEW-9` (`run2251`) find the static isotropic $E_8$ 3D covariance $G_{\Pi_5} = S_{\Pi_5} C_8^{-1} S_{\Pi_5}^T$ has exact eigenvalues $[1, 1, 4]$ (a $4:1:1$ cigar in variance, factor $2$ in length along $\hat{u} = (1,1,-1)/\sqrt{3}$), which neither $\Sigma$ nor the bracket rounds off.

What is new: exact decomposition of the factor $4$ along $\hat{u}$, direct exact tests of Candidates (a), (b), (c) without putting in a manual factor $2$, and an exhaustive SymPy scan over all lattice-to-lattice intertwiners in the $g_5$, $g_Z$, and $g_\tau$ families to find whether any map sends $\Lambda_{E_8} \to M$ (or onto $M$) with spherical $1:1:1$ covariance in Frame (B) or Frame (T).

## What is tested and why

1. **Exact decomposition of $G_{\Pi_5}$:** Split $G_{\Pi_5} = G_{P_1} + G_{P_2} + G_{P_3}$ using the tick's orthogonal projectors $P_1$ ($b$), $P_2$ ($u_2$), and $P_3$ ($V_3$) in both Frame (T) ($\tau$-orthogonal) and Frame (B) ($b$-orthogonal), and express Frame (T) eigenvalues in terms of Frame (B) ratios $c_2/c_3$ and $-c_1/c_3$ via the Lorentz boost between $b$ and $\tau$.
2. **Candidate (a) (clock of two $W u_2 = -u_2$, reading once per pair of ticks):** Test $(I+W)/2$ (averaging a pair of ticks), $W^2$ (stepping by two ticks), and explicit $\frac{1}{2}P_2$ scaling on $G_{\Pi_5}$ and on lattice integrality of the $8$ simple roots of $E_8$.
3. **Candidate (b) (chronon edge with two ends, $\Pi_5$ or $\Phi_5$ counting both ends of $u_2$):** Check exact $\Pi_5$ images of $c_4$, $-c_5$, and $u_2 = c_4 - c_5$, and test rescaling the $\hat{u}$ axis by $1/2$ in 3D space ($A_3^*$).
4. **Candidate (c) (root vs weight norm: $|u_2|^2 = 2$ vs $|w_k|^2 = 2/3$):** Check the norm ratio $3$ in Frame (B) across $\Phi_5$, $\Phi_Z$, and $\Phi_\tau$ (`CRY-1836`), together with their $E_8 \to M$ denominators and Frame (T) / Frame (B) axis ratios.
5. **Exact lattice-to-lattice scan over $g_5, g_Z, g_\tau$:** Parameterize all linear maps $\Pi = A \Pi_5$ commuting with $g_5$ (by $k_1 \in \mathbb{Q}$ on $(1,1,1,0)$, $k_2 \in \mathbb{Q}$ on $(1,1,1,-2)$, and $z = p + q\omega \in \mathbb{Q}(\omega)$ on $V_3$), derive exact integer conditions for $A \in M_4(\mathbb{Z})$ ($\Pi(\Lambda_{E_8}) \subseteq M$), scan $|k_1|, |k_2|, |p|, |q| \le 6$ for exact `1:1:1` in Frame (B) and Frame (T), and repeat for $g_Z$ and $g_\tau$.

## Predictions (written before running)

- **Q1-P1 (Exact decomposition):** In Frame (T), $G_{\Pi_5} = \frac{5}{8}\hat{u}\hat{u}^T + \frac{27}{8}\hat{u}\hat{u}^T + (I_3 - \hat{u}\hat{u}^T)$, where $\frac{5}{8} + \frac{27}{8} = 4$ along $\hat{u} = (1,1,-1)/\sqrt{3}$. This comes from two distinct effects: (i) $q_5$'s Frame (B) ratio $c_2/c_3 = 3$, and (ii) the Frame (B) to Frame (T) boost $v = 1/3$ ($\gamma^2 = 9/8$) turning $3$ into $3 \cdot \frac{9}{8} = \frac{27}{8}$ and mixing in $\frac{5}{8}$ from $b$ ($3 \cdot \frac{9}{8} + 5 \cdot \frac{1}{8} = 4$).
- **Q1-P2 (Candidate (a): clock of two):** Averaging $(I+W)/2$ annihilates $u_2$ and leaves `5/2 : 1 : 1` ($2.5:1:1$); $W^2$ leaves `4:1:1` unchanged; halving $P_2$ alone gives `47/32 : 1 : 1` ($1.46875:1:1$) and introduces half-integers on $E_8$ roots. None removes the $2$ cleanly to `1:1:1`.
- **Q1-P3 (Candidate (b): two ends of $u_2$):** $\Pi_5(c_4) = (0,0,0,-1)$ and $\Pi_5(-c_5) = (1,1,1,-1)$, so $\Pi_5(u_2) = \Pi_5(c_4 - c_5) = (1,1,1,-2)$ literally sums both ends of the $u_2$ edge (coefficient $-2$ on $n_4$). However, halving $\hat{u}$ in 3D space divides $b$'s $\frac{5}{8}$ contribution too and breaks $A_3^*$ lattice integrality ($s_4/2 \notin A_3^*$).
- **Q1-P4 (Candidate (c): $|u_2|^2 = 2$ vs $|w_k|^2 = 2/3$):** This factor $3$ is the exact source of `3:1:1` in Frame (B). Switching from $A_2^*$ weights to $A_2$ roots (as in $\Phi_Z$ or by scaling $V_3$ in $g_5$ by $1 - \omega$ of norm $3$) removes the factor $3$ completely in Frame (B) (`1:1:1`), leaving only the $b \to \tau$ boost contribution in Frame (T) (`4/3 : 1 : 1` for $g_5$ with $z = 1-\omega, k_1 = k_2 = 1$; `23/15 : 1 : 1` for $\Phi_Z$, which has denominators $\{1,3,5,15\}$ on $E_8$).
- **Q1-P5 (Lattice-to-lattice scan):** No lattice bijection ($|\det A| = 1$) in the $g_5$ family achieves `1:1:1` in either Frame (B) or Frame (T). However, non-bijective lattice-to-lattice sublattice homomorphisms ($A \in M_4(\mathbb{Z})$, $|\det A| > 1$) DO exist: $z = 1-\omega$ ($\det = 3 \dots$) reaches `1:1:1` in Frame (B), and checking $27 k_2^2 + 5 k_1^2 = 8(p^2 - pq + q^2)$ (e.g. $k_1 = k_2 = 1 \implies p^2 - pq + q^2 = 4$, i.e. $z = 2$, $27 + 5 = 32 = 8 \cdot 4$!) reaches **exact `1:1:1` in Frame (T)**! Test exact integrality of $A \in M_4(\mathbb{Z})$ at $(k_1, k_2, p, q) = (1, 1, 2, 0)$ ($z = 2$) and scan all solutions of minimal index $|\det A|$.

## Results (verified by rerun diff against out.txt)

1. **Exact $P_1 + P_2 + P_3$ decomposition of $G_{\Pi_5}$:**
   - Total covariance eigenvalues in Frame (T): `[1, 1, 4]` (`4:1:1` cigar, length factor $2$ along $\hat{u} = (1,1,-1)/\sqrt{3}$).
   - $P_1$ ($b$, $\Pi_5(b) = [5,5,5,0]$) contributes `[0, 0, 5/8]` along $\hat{u}$.
   - $P_2$ ($u_2$, $\Pi_5(u_2) = [1,1,1,-2]$) contributes `[0, 0, 27/8]` along $\hat{u}$.
   - $P_3$ ($V_3$, weights $|w_0|^2 = 2/3$) contributes `[0, 1, 1]` perpendicular to $\hat{u}$.
   - Sum along $\hat{u}$: $5/8 + 27/8 = 32/8 = 4$, produced by Frame (B)'s $c_2/c_3 = 3$ boosted by $\gamma^2 = 9/8$ ($v = 1/3$, $v^2 = 1/9$) between $b$ and $\tau$: $3 \cdot \frac{9}{8} + 5 \cdot \frac{1}{8} = 4$.

2. **Candidate (a) (clock of two, $W u_2 = -u_2$):**
   - Averaging $(I+W)/2$ gives `[1/4, 1/4, 5/8]` (`5/2 : 1 : 1`), because it kills $u_2$ and shrinks $V_3$ by $|(1+\omega)/2|^2 = 1/4$.
   - Killing $P_2$ alone ($P_1 + P_3$) leaves `[5/8, 1, 1]` (`5/8 : 1 : 1`).
   - Stepping by $W^2$ leaves `[1, 1, 4]` unchanged.
   - Halving $P_2$ alone ($I - P_2/2$) gives `[1, 1, 47/32]` (`1.46875 : 1 : 1`) and introduces denominators `[1, 2, 4]` on $E_8$ simple roots.

3. **Candidate (b) (chronon edge with two ends, $u_2 = c_4 - c_5$):**
   - Exact images: $\Pi_5(c_4) = [0, 0, 0, -1]$, $\Pi_5(-c_5) = [1, 1, 1, -1]$, summing to $\Pi_5(u_2) = [1, 1, 1, -2]$. Thus $\Pi_5$ literally counts both ends of the $u_2$ edge to yield $-2$ on $n_4$.
   - However, halving $\hat{u}$ in 3D space sends $s_4 \mapsto s_4/2$ ($2 s_4^{\text{half}} = [-1/2, -1/2, 1/2]$, leaving the $A_3^*$ lattice by half-integer steps) and scales $b$'s $\frac{5}{8}$ part together with $u_2$.

4. **Candidate (c) (root vs weight norm: $|u_2|^2 = 2$ vs $|w_0|^2 = 2/3$, ratio $3$):**
   - $\Phi_5$: Frame (B) `3:1:1`, Frame (T) `4:1:1`, $E_8 \to M$ bijection (denominators `[1]`).
   - $\Phi_Z$: Frame (B) `1:1:1`, Frame (T) `[1, 1, 23/15]` (ratio `23/15`), $E_8 \to M$ denominators `[1, 3, 5, 15]`.
   - $\Phi_\tau$: Frame (B) `1/6:1:1`, Frame (T) `[1/6, 1, 1]` (ratio `6`), $E_8 \to M$ denominators `[1, 2, 3, 6]`.

5. **Exact scan over $g_5, g_Z$ lattice-to-lattice maps ($\Pi(\Lambda_{E_8}) \subseteq M$):**
   - In the $g_5$ family ($A \Pi_5$ with $A \in M_4(\mathbb{Z})$), there are `12` lattice bijections ($|\det A| = 1$); **none** achieves `1:1:1` in either Frame (B) or Frame (T).
   - **Minimal Frame (B) `1:1:1` lattice map:** $k_1 = 3, k_2 = 1, z = -2 - \omega$ ($|z|^2 = 3$), index $9$ in $M$ (integrality requires $k_1 \equiv p+q \pmod 3$, forcing $k_1 = 3$ when $|z|^2 = 3$), Frame (T) eigenvalues `[3, 3, 9]`.
   - **Minimal Frame (T) `1:1:1` lattice map:** $k_1 = 1, k_2 = 1, z = -2 + 0\omega$ ($|z|^2 = 4$), **index $4$** in $M$, matrix
     $$A = \begin{pmatrix} -1 & 1 & 1 & 0 \\ 1 & -1 & 1 & 0 \\ 1 & 1 & -1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix},$$
     Frame (B) ratio `3/4`, Frame (T) eigenvalues `[4, 4, 4]` (**exact `1:1:1` sphere**). It fixes $b$, $u_2$, and $n_4$ and scales $V_3$ by $-2$, removing the $2$ in length cleanly in one place on a lattice-to-lattice sublattice of index $4$ inside $M$.
   - In the $g_Z$ family, no Frame (T) `1:1:1` integer map $\Pi(\Lambda_{E_8}) \subseteq M$ appeared in the scanned range ($k_1 \le 15, k_2 \le 7, |p|,|q| \le 6$).

## Verdicts on Predictions

- **Q1-P1 (Exact decomposition): Confirmed.** $4 = \frac{5}{8} + \frac{27}{8}$ splits cleanly between $q_5$'s Frame (B) factor $3$ and the $b \leftrightarrow \tau$ boost $\gamma^2 = 9/8$ ($v = 1/3$).
- **Q1-P2 (Candidate (a)): Confirmed negative.** Every two-tick averaging or $P_2$-halving attempt fails to yield `1:1:1` and breaks $E_8 \to M$ integrality when rescaling $P_2$.
- **Q1-P3 (Candidate (b)): Confirmed (structural explanation, fails 3D lattice test).** $\Pi_5(u_2) = \Pi_5(c_4) + \Pi_5(-c_5) = (1,1,1,-2)$ does count both ends, while halving $\hat{u}$ in 3D space leaves $A_3^*$ at half-steps $(-1/4, -1/4, 1/4)$.
- **Q1-P4 (Candidate (c)): Confirmed.** $|u_2|^2 / |w_0|^2 = 3$ is the exact origin of Frame (B)'s `3:1:1`, removed completely in Frame (B) by $\Phi_Z$ (or $z = 1-\omega$), leaving Frame (T)'s boost asymmetry `23/15` or `4/3`.
- **Q1-P5 (Lattice scan): Confirmed with sharper Frame (B) integrality constraint.** No $g_5$ bijection gives `1:1:1`. In Frame (B), integrality forces $k_1 = 3$ (index $9$) rather than $k_1 = 1$, whereas in Frame (T), $(k_1, k_2, z) = (1, 1, -2)$ requires only index $4$ in $M$ and hits exact `[4, 4, 4]` (`1:1:1`) by fixing $b, u_2, n_4$ and doubling $V_3$ by $-2$.

## Limits

- Standard reflection order and one $\Phi_5, \Phi_Z, \Phi_\tau$ choice from `CRY-1836`.
- Finite parameter box $|k_1|, |k_2|, |p|, |q| \le 6$ for the $g_5$ scan ($g_Z$ scan $k_1 \le 15, k_2 \le 7$).
- The minimal Frame (T) `1:1:1` lattice map in $g_5$ has index $4$ in $M$, not $1$ (no bijection in $g_5$ is spherical).

