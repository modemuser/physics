# run2254: The round map Lambda = W^2 + W^-2 - I, CRY-1477 latch flips, and the Hurwitz 24-cell bound state

## Search summary (before predictions)

- `CRY-1477` (`TheFrameAsOneStep`) and `CRY-1472` (`TheLatchTurnsInFour`) prove that the latch's two commuting reflections $s_1 = S[1]$ (`sMat 0`) and $s_2 = S[2]$ (`sMat 1`) generate $\{I, s_1, s_2, s_1 s_2\} \cong \mathbb{Z}/2 \times \mathbb{Z}/2$ and make $s_1 W^{30} s_0 W^{30} s_1 W^{30} s_0 W^{30} = 1$ across four days.
- `CRY-060` and `CRY-869` identify a four's $24$ roots ($D_4$) with the $24$ Hurwitz unit quaternions $2T = Q_8 \cup \frac{\pm 1 \pm i \pm j \pm k}{2}$.
- `CRY-1836`, `CRY-NEW-4`, `CRY-NEW-5`, `CRY-NEW-10`, and `CRY-NEW-11` establish $\Sigma = I + W + W^{-1}$, the index-$4$ round map $A = [[-1,1,1,0],[1,-1,1,0],[1,1,-1,0],[0,0,0,1]]$, and the unique `C_ref44` bound state on `D4_ball_25`.

What is new: identifying $A$ with the tick's own two-tick symmetric sum $\Lambda = W^2 + W^{-2} - I$, comparing $\Pi_5 \circ \Lambda$ against the four-frame map $v_{C_4}$, testing whether `CRY-1477`'s latch flips permute the four cosets of $E_8 / \Lambda E_8$ and cover $M$ once under $\Pi_5 \circ \Lambda$, and completely characterizing the unique `C_ref44` Hurwitz 24-cell bound state.

## What is tested and why

1. **The symmetric pair $(\Sigma, \Lambda)$ and comparison with $C_4$:**
   - Verify $\Lambda = W^2 + W^{-2} - I = \Sigma^2 - 2\Sigma - 2I \in M_8(\mathbb{Z})$, $\det \Lambda = 4$, Smith forms $\operatorname{SNF}(\Lambda) = \operatorname{diag}(1^6, 2^2)$ and $\operatorname{SNF}(A) = \operatorname{diag}(1^2, 2^2)$, $\Pi_5 \circ \Lambda = A \circ \Pi_5$, and $S_{\Pi_5} \Lambda C_8^{-1} \Lambda^T S_{\Pi_5}^T = 4 I_3$ (exact `{4, 4, 4}` sphere in Frame (T)).
   - Compare $\Pi_5 \circ \Lambda$ with the four-frame map $v_{C_4}$ and $\Pi_5 \circ (I + C_4 + C_4^2 + C_4^3)$ (ranks, kernels, row spaces).
2. **Addendum (`CRY-1477` latch flips vs $E_8 / \Lambda E_8$ and $M / A M$):**
   - Check whether $s_1, s_2, s_1 s_2$ preserve $\Lambda E_8$, count which cosets of $M / A M$ are hit by $\bigcup_g \Pi_5(g \Lambda E_8)$ and $\bigcup_g \Pi_5(\Lambda_g E_8)$ (where $\Lambda_g = g \Lambda g$), inspect coset orbits of all $240$ roots under $\{I, s_1, s_2, s_1 s_2\}$, and compare with the nine-cell's $A_3$ tetrahedron vertices $\{h, a_1, a_2, a_3\}$ (`run2246`).
3. **The Hurwitz 24-cell bound state on `D4_ball_25` under `C_ref44`:**
   - Verify exact zero amplitude on all $48$ radial edges to the origin and uniform $\pm 1/\sqrt{192}$ on the $192$ directed edges of the 24-cell shell; construct an explicit isometry to the 24 Hurwitz unit quaternions $2T$; check the cyclic triality flow across the three 8-vertex 16-cell cosets $C_0 \to C_1 \to C_2 \to C_0$ of $Q_8 \subset 2T$, vertexwise octupole moments (degrees $0, 1, 2, 3$), left/right $2T$ multiplication invariance, conjugation, $W(D_4)$ stabilizer order, and tick count classes of the 24 $D_4$ roots.

## Predictions (written before running)

- **P1 (Symmetric pair & $C_4$ comparison):** $\Sigma$ and $\Lambda = W^2 + W^{-2} - I = \Sigma^2 - 2\Sigma - 2I$ form the 1-tick and 2-tick symmetric sums with Frame (T) covariance $\{4, 4, 4\}$ (`1:1:1`) under $\Pi_5 \circ \Lambda$. However, $\Pi_5 \circ \Lambda$ is **not** the same map as $v_{C_4}$ (`ker(Pi5 o Lambda) = V5 != ker(v_C4)`, combined row-space rank `7`, sharing only the 1D `b` functional).
- **P2 (Addendum: Latch flips on $E_8 / \Lambda E_8$ and $M / A M$):** Negative prediction: $s_2$ preserves $\Lambda E_8$ ($\Pi_5(\alpha_2) = (0,0,0,-1) \in A M$), while $s_1$ does not ($\Pi_5(\alpha_1) = (0,-1,0,0)$ lies in coset `(0,1)`). Therefore `{I, s1, s2, s1*s2}` do NOT permute all 4 cosets as $\mathbb{Z}/2 \times \mathbb{Z}/2$, and $\bigcup_g \Pi_5(g \Lambda E_8)$ covers only **2 of the 4** cosets (`(0,0)` and `(0,1)`, index 2 in $M$), NOT all of $M$. Instead, the 4 vertices $\{h, a_1, a_2, a_3\}$ of the nine-cell's $A_3$ tetrahedron hit all 4 cosets `{(0,0), (1,0), (0,1), (1,1)}` and tile $M$ once, with $W$ fixing `(0,0)` and cycling the 3 nonzero cosets.
- **P3 (Hurwitz 24-cell bound state):** The unique `C_ref44` bound state vanishes identically on all $48$ radial edges to $0$, lives uniformly ($\pm 1/\sqrt{192}$) on all $192$ directed edges of the 24-cell shell, equals the cyclic triality flow $C_0 \to C_1 \to C_2 \to C_0$ across the 3 $Q_8$-cosets of $2T$, has exact zero vertexwise moments of degrees $0, 1, 2$ and nonzero octupole moment of degree $3$, is invariant under all $24$ left and $24$ right Hurwitz quaternion multiplications, and has exact symmetry subgroup $W^+(D_4)$ of order `96` (out of `192` in $W(D_4)$).

## Results (verified by rerun diff against out.txt)

1. **Part 1 (The symmetric pair $(\Sigma, \Lambda)$ and $C_4$ comparison):**
   - $\Sigma = I + W + W^{-1}$ has exact eigenvalues $3$ on $b$, $-1$ on $u_2$, $0$ on $V_3$, $\varphi$ on $V_{(5,1)}$, $-1/\varphi$ on $V_{(5,2)}$.
   - $\Lambda = W^2 + W^{-2} - I = \Sigma^2 - 2\Sigma - 2I \in M_8(\mathbb{Z})$ has $\det(\Lambda) = 4$, $\operatorname{SNF}(\Lambda) = [1, 1, 1, 1, 1, 1, 2, 2]$, and exact eigenvalues $1$ on $b$ and $u_2$, $-2$ on $V_3$, $-\varphi^2$ on $V_{(5,1)}$, and $-1/\varphi^2$ on $V_{(5,2)}$.
   - On $M$, $\Pi_5 \circ \Lambda = A \circ \Pi_5$ with $A = g_5^2 + g_5^{-2} - I = [[-1,1,1,0],[1,-1,1,0],[1,1,-1,0],[0,0,0,1]]$, $\operatorname{SNF}(A) = [1, 1, 2, 2]$, and Frame (T) covariance $S_{\Pi_5}\Lambda C_8^{-1}\Lambda^T S_{\Pi_5}^T = 4 I_3$ (`{4, 4, 4}`).
   - Comparing $\Pi_5 \circ \Lambda$ with $v_{C_4}$: both have rank `4`, their stacked matrix has rank `7`, and their row-space intersection has dimension `1` (the $b$ linear functional only); $\Pi_5 \circ (I + C_4 + C_4^2 + C_4^3)$ has rank `4` and is also a different map.

2. **Addendum (`CRY-1477` latch flips $\{I, s_1, s_2, s_1 s_2\}$ vs nine-cell tetrahedron on $E_8 / \Lambda E_8$ and $M / A M$):**
   - Lattice preservation: `preserves_Lambda_E8 = {'I': True, 's1': False, 's2': True, 's1*s2': False}`.
   - Image cosets in $M / A M$: both $\bigcup_g \Pi_5(g \Lambda E_8)$ and $\bigcup_g \Pi_5(g \Lambda g E_8)$ hit only `[(0, 0), (0, 1)]` (`2` of `4` cosets, index $2$ in $M$), because $s_2$ fixes every coset mod $A M$.
   - Over the 240 roots, the latch $\{I, s_1, s_2, s_1 s_2\}$ creates orbits of size `1` (`128` roots) and size `2` (`112` roots) in both $M / A M$ and $E_8 / \Lambda E_8$, never size `4` (whereas $C_4$ produces sizes `4: 48, 3: 128, 2: 24, 1: 40` in $M / A M$).
   - By contrast, the four vertices $\{h, a_1, a_2, a_3\}$ of the nine-cell's $A_3$ tetrahedron (`run2246`) hit `[(0, 0), (1, 0), (1, 1), (0, 1)]` (all `4/4` cosets, partitioning $M$ once as $\bigsqcup (v + A M) = M$), with $W$ ($g_5$) fixing `(0, 0)` and cycling `(1, 0) -> (0, 1) -> (1, 1) -> (1, 0)`.

3. **Part 2 (Unique `C_ref44` bound state on `D4_ball_25` / Hurwitz 24-cell):**
   - Amplitude vanishes identically on all `48` radial edges to the origin (`max |amp| = 7.77e-16`), and takes uniform values $\pm 1/\sqrt{192}$ on all `192` directed edges of the 24-cell shell.
   - Under an explicit isometry onto the 24 Hurwitz unit quaternions $2T$, the three 8-vertex 16-cell cosets $C_0 = Q_8, C_1 = \omega Q_8, C_2 = \omega^2 Q_8$ carry the exact cyclic triality flow (`|<psi, flow>| = 1.000000000000`): $+1/\sqrt{192}$ on $C_0 \to C_1 \to C_2 \to C_0$ and $-1/\sqrt{192}$ on the reverse $96$ edges.
   - Vertexwise moments at each Hurwitz vertex (8 neighbors forming a 3-cube split $4+4$ into dual tetrahedra): `deg0 = 0.00e+00`, `deg1 = 0.00e+00`, `deg2 = 6.94e-18`, `deg3_octupole = +0.07216878`.
   - Exact symmetries: invariant (`+1`) under ALL 24 left multiplications $q \mapsto u q$ and ALL 24 right multiplications $q \mapsto q u$ ($u \in 2T$); quaternion conjugation $q \mapsto \bar{q}$ acts as `-1`; all 24 $D_4$ root reflections act as `-1`; exact Coxeter group $W(D_4)$ (order 192, generated by the 4 simple $D_4$ root reflections) acts as `{1: 96, -1: 96}` (invariant under $W^+(D_4)$, negated by odd words), while the coordinate signed-permutation group $W(B_4)$ fixing $Q_8$ splits as `{1: 192}` (even sign flips) / `{-1: 192}` (odd sign flips).
   - Tick distribution of the 24 $D_4$ roots: $\langle r, b \rangle$ counts `{-6: 2, -5: 1, -4: 1, -3: 3, -2: 2, -1: 2, 0: 2, 1: 2, 2: 2, 3: 3, 4: 1, 5: 1, 6: 2}`, with `2` roots in $V_5$ (movers) and `2` in $V_4$ (still).

## Verdicts on Predictions

- **P1 (Symmetric pair & $C_4$): Confirmed.** $\Lambda = W^2 + W^{-2} - I$ gives exact $\{4, 4, 4\}$ under $\Pi_5$, and $\Pi_5 \circ \Lambda \neq v_{C_4}$ (`vstack_rank = 7`).
- **P2 (Addendum: Latch flips on $E_8 / \Lambda E_8$ and $M / A M$): Confirmed negative.** The latch flips $\{I, s_1, s_2, s_1 s_2\}$ cover only `2/4` cosets (`index 2` in $M$) rather than permuting all 4 cosets as $\mathbb{Z}/2 \times \mathbb{Z}/2$; the nine-cell $A_3$ tetrahedron $\{h, a_1, a_2, a_3\}$ realizes all 4 cosets and covers $M$ once.
- **P3 (Hurwitz 24-cell bound state): Confirmed.** Exact cyclic triality flow on $2T$, zero on all 48 radial edges, vanishing degrees $0,1,2$ and nonzero 3-cube octupole, $2T \times 2T$ and $W^+(D_4)$ invariant.

## Limits

- Standard reflection order only for $\Pi_5, W, s_1, s_2, C_4$.
- Explores one $D_4$ root subsystem inside $E_8$ (chosen from the central node and three neighbors of the Cartan matrix).

