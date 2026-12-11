# Predictions for Run 2027: Multi-Storey Complex Structures & Mirror-Lift `i` Unification

Written before creating or running `sims/run2027/run.py`.

## Part 1: Exact Algebra of Complex Units ($J, J_{13}, J_{18}, J_{25}, \hat w^{15}, n_{ij}$)

1. **Non-commutativity ($[J, \tilde J_k] \ne 0$, $\{J, \tilde J_k\} \ne 0$):**
   On $\mathbb{R}^8$, $c_8$'s canonical quarter-turn $J$ ($J^2 = -I_8$) and the $C_8$-skew-adjoint pocket operators $\tilde J_N = C_8^{-1} Q_{N, J_N}$ induced by $E_{13}$'s $J_{13} = c_{13}^2$ (on $\Phi_8$), $E_{18}$'s $J_{18} = c_{18}^3$ (on $\Phi_{12}$), and $E_{25}$'s quarter-turn $J_{25}$ (on $\Phi_{18}$) will **neither commute nor anticommute** with $J$ or with each other, because $c_8$ and $c_N$ ($N \ge 13$) do not share invariant subspaces on $\mathbb{R}^8$. Consequently $C_8 [J, \tilde J_k]$ is strictly skew-symmetric (providing a valid Hermitian imaginary part) and $C_8 \{J, \tilde J_k\}$ is strictly symmetric.

2. **Contraction of $\tilde J_N$ on $\mathbb{R}^8$:**
   While $J_N^2 = -P_N$ holds exactly on the pocket $V_N \subset \mathbb{R}^N$, the restricted operator $\tilde J_N = C_8^{-1} Q_{N, J_N}$ on $\mathbb{R}^8$ has rank $4$ ($N=13, 18$) or $6$ ($N=25$), with nonzero eigenvalues $\pm i \sigma_a$ strictly contracted ($0 < \sigma_a < 1$), so $\tilde J_N^2 \ne -P_N^{(8)}$ on $\mathbb{R}^8$.

3. **Mirror and half-day conjugation ($s_\gamma, s_{ij}$ vs $J, \tilde J_k$):**
   On $\mathbb{R}^8$, a reflection $s$ ($s_\gamma = W^{15}$ or any mover reflection $s_{ij}$) has eigenvalue multiplicities $(+1)^7, (-1)^1$. Hence $s J s^{-1} = -J$ is impossible (which would require trace $0$ and $\det = +1$ for $s$), and $s J s^{-1} = +J$ is likewise impossible because a single reflection does not preserve all four $J$-eigenplanes. Thus conjugation by $s_\gamma$ or $s_{ij}$ sends $J$ to a genuinely different complex structure $s J s^{-1} \ne \pm J$ (neither preserving nor cleanly flipping $J \leftrightarrow -J$).

4. **$n_\gamma$ vs $n_{ij}$ on $248$ states, and $g_8$ invariance:**
   In the Tits group on $E_8$'s 240 root vectors, $n_\gamma = \hat w^{15}$ and $n_{ij}$ commute whenever $\langle \gamma, m_{ij}\rangle = 0$ and satisfy the braid relation $n_\gamma n_{ij} n_\gamma = n_{ij} n_\gamma n_{ij}$ when $\langle \gamma, m_{ij}\rangle = \pm 1$; none anticommute unless $m_{ij} = \pm \gamma$. Under the unique $g_8 \in W(E_8)$ conjugating standard to bipartite Coxeter orders, $g_8^T Q_{N, J_N, \text{bip}} g_8 = Q_{N, J_N, \text{std}}$ holds identically for $N=13, 18, 25$.

5. **Sector conjugation breaking (`CRY-1698`):**
   In `CRY-1698`, the $(+i, -i)$ and $(-i, +i)$ mirror-lift sector projections of $(Q, u^c)$ are complex conjugates under the real bracket pairing and give identical masses. When the mirror's $i$ meets the shared $i$ of $h_{O, J_k}(a, b) = \langle a, O b\rangle + i \langle a, O J_k b\rangle$ (evaluating both $(+i, -i)$ and $(-i, +i)$ with the same $h_{O, J_k}$ rather than conjugating $h_{O, J_k}$), the two opposite sector choices will yield **different** singular-value spectra whenever $O J_k$ couples the mirror pair asymmetrically.

## Part 2: Mass & CKM Probe Predictions

6. **Exact `std == bip_g8_tits` invariance:**
   Every tested pairing $h_{O, J_k}$ and commutator pairing $(C_8, C_8 [J, \tilde J_k])$ will be invariant between `standard` and `bipartite_g8_tits` to $< 10^{-60}$ at 70-dps `mpmath` on both `tick_frame_label` Plain `5-2` and `old_label` Copy-4 seesaw.

7. **Mass & CKM shifts (open / uncertain outcome):**
   - On `tick_frame_label` Plain `5-2` (`P`-seesaw + 10-vs-5bar, and `E38` Mercator weights), we predict that $J_{18}$, $J_{25}$, and commutators $[J, \tilde J_k]$ will give rank-3 up quarks, split `lep` from `dn`, and turn on $J_{\text{CKM}} \ne 0$, shifting the spectra relative to $J$ and $J_{13}$. **Unknown:** whether any new $J_k$ or $[J, \tilde J_k]$ pairing beats `run2022`'s `13_J13 P=34` benchmark (`all13 = 2.040x` PDG, `all12 = 3.088x`) or improves the zero-parameter `E38` Mercator `run2023` baseline.
   - On `old_label` Copy-4 seesaw (`(E18, E25, E38, E38)` weights), we predict `J_18`, `J_25`, and `[J, J_k]` shift CKM angles and `J_CKM` while keeping `lep != dn`. **Unknown:** whether any breaks `run2020`'s `2.93x` CKM+mass wall (`1.18x` on 9 masses alone).
