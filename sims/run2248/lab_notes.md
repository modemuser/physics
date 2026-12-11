# run2248: forward projection of candidate grids vs 3D hydrogen density (Step 3, 11 Dec 2026)

Forward comparison of candidate 2D/4D $E_8$ grids run through holons and the projections ($\Pi_5 = \Phi_5^{-1} \circ P_{V_4}$ and $v_{C_4}$) against hydrogen's 3D radial densities $P_{1s}(r)$ and $P_{2s}(r)$ and spherical symmetry.

## Searched first
Prior searches in `run2246` and `run2247` (`CRY-1835`, `CRY-1836`, `CRY-1492`, `CRY-1706`, `CRY-2087`, `CRY-NEW-4`, `CRY-NEW-5`).
- On file: `CRY-2087` tests hydrogen 1s, 2s, 2p on the BCC net at $a_B = 8$ links; `CRY-NEW-4` (`run2246`) computed $\Pi_5$ and $v_{C_4}$ on the 9-cell $S_a$ and showed $V_3$ projects onto $A_2^*$ while $\ker \Pi_5 = V_5$; `CRY-NEW-5` (`run2247`) built the 5-fold quasicrystal on $V_{5,1}$ inside $V_5$.
- Not on file: running either the $V_3$ hexagonal grid (Reading 5) or the $V_{5,1}$ quasicrystal screen (Addendum 2) forward through holons and $\Pi_5 / v_{C_4}$ into 3D space and comparing inertia ratios and radial densities against hydrogen 1s and 2s.

## Tested
1. Exact spatial projection ranks and singular values of $s_\tau \circ \Pi_5$ and $s_\tau \circ v_{C_4}$ on $V_3$, $V_{5,1}$, $V_{5,2}$, and $V_5$.
2. Forward Model 1 (Reading 5): hexagonal $A_2$ grid on $V_3$ (radius 6), bare and smeared over 240 root neighbours, projected via $\Pi_5$ and $v_{C_4}$.
3. Forward Model 2 (Addendum 2): pure $A_4$ 5-fold quasicrystal ($R_2 = 1.0$, $R_{\text{screen}} = 8.0$), bare and smeared over 20 movers / 240 roots, projected via $v_{C_4}$ (uniform, exponential $e^{-\kappa|q|}$, and modem $\omega = (1 + e^{2\kappa|q|})^{-1}$ weights).
4. Forward Model 3 (6D $E_8$ ball + $\Pi_5$): exact enumeration of $(A_4^{\text{still}})^*$ inside $|y|^2 \le R_\perp^2 = 9.0$ weighted by exact $V_{5,2}$ disk area $\pi(R_\perp^2 - |y|^2)$ (cross-checked against direct 6D point counting at $R_\perp = 2.0$), plus smooth exponential window $e^{-|y|/w_0}$.
5. Standalone SVG figures: `forward_radial.svg`, `forward_slices.svg`.

## Predictions (written before running)
- **F1 (Exact spatial ranks):** $\operatorname{rank}(s_\tau \circ \Pi_5|_{V_3}) = 2$ and $\operatorname{rank}(s_\tau \circ \Pi_5|_{V_5}) = 0$; under $v_{C_4}$, $\operatorname{rank}(s_\tau \circ v_{C_4}|_{V_3}) = 2$ while $\operatorname{rank}(s_\tau \circ v_{C_4}|_{V_5}) = 3$. Hence $v_{C_4}$ lifts the 5-fold quasicrystal space $V_5$ into a genuine 3D cloud, whereas $V_3$ stays flat (2D) under both projections.
- **F2 (Hexagonal $V_3$ grid):** Pure $A_2 \subset V_3$ projects to a flat 2D plane ($\lambda_1 / \lambda_3 = 0$). Smearing over 240 roots produces only a thin slab ($\lambda_1 / \lambda_3 \ll 1$), failing spherical 3D symmetry.
- **F3 (5-fold quasicrystal via $v_{C_4}$):** Projects to a genuine 3D cloud ($\lambda_1 > 0$) with no extra rules, but is anisotropic ($\lambda_1 / \lambda_3 < 0.5$) because $C_4$ breaks $W$'s symmetry and $R_2 = 1$ narrows $V_{5,2}$. Bare uniform weights drop sharply at the boundary; radial exponential weighting $e^{-\kappa|q|}$ raises cosine overlap with $P_{1s}(r)$ above $0.90$ at matched scale while keeping 3D anisotropy.
- **F4 (6D $E_8$ ball via $\Pi_5$):** Produces a near-isotropic 3D ball ($\lambda_1 / \lambda_3 > 0.7$) whose hard-ball radial density $\bar{\rho}(r)$ is compact/parabolic rather than exponential; switching to a smooth exponential window $e^{-|y|/w_0}$ matches $P_{1s}(r)$ with cosine overlap $> 0.97$.

## Results [exact ranks/SVs + exhaustive forward enumeration; 0 diff on rerun]

1. **Exact 3D spatial ranks and singular values (`s_tau` projections):**
   - Ranks: `Pi5` on $V_3$ = $2$, `Pi5` on $V_5$ = $0$; `v_C4` on $V_3$ = $2$, `v_C4` on $V_5$ = $3$.
   - Singular values of $s_\tau \circ v_{C_4}$: on $V_3$: $(2.0, \sqrt{2})$; on $V_{5,1}$ ($72^\circ$): $(2.3740, 1.7013)$;
     on $V_{5,2}$ ($144^\circ$): $(1.0789, 1.0515)$; on full $V_5$: $(2.3815, 2.0, 1.0623)$.
2. **Model 1 (Hexagonal $A_2$ on $V_3$, 127 grid sites):**
   - Bare inertia ratios: `0.000 : 1.000 : 1.000` under $\Pi_5$ (exact circle in plane $\perp s(n_4)$),
     `0.000 : 0.500 : 1.000` under $v_{C_4}$ (ellipse with axis ratio $\sqrt{2}$).
   - Smeared over all 240 roots: `0.056 : 1.000 : 1.000` ($\Pi_5$) and `0.018 : 0.509 : 1.000` ($v_{C_4}$).
3. **Model 2 (Addendum 2: 5-fold quasicrystal on $V_{5,1}$ via $v_{C_4}$, 301 sites, $R_2 = 1.0$, $R_{\text{screen}} = 8.0$):**
   - Inertia ratios: `0.0031 : 0.5166 : 1.0000` bare; `0.0090 : 0.5222 : 1.0000` smeared over 20 movers;
     `0.0139 : 0.5269 : 1.0000` smeared over 240 roots. Because $R_2 = 1$ limits the 3rd direction, it
     projects as an elliptical pancake in 3D space.
   - Radial comparison vs hydrogen: bare ($\langle r \rangle = 11.08$ links) gives `cos_1s = 0.8414` at
     $a_B = 8$ (`0.8217` at matched $a_B = 7.39$); exponential screen weight $e^{-0.5|q|}$ ($\langle r \rangle = 6.96$)
     gives `cos_1s = 0.8901` (`L1 = 0.4586`) at matched $a_B = 4.64$; modem weight $\omega(q) = (1 + e^{|q|})^{-1}$
     ($\langle r \rangle = 4.68$) gives `cos_1s = 0.8760` (`cos_2s = 0.6963` at $a_B = 8$).
4. **Model 3 (6D $E_8$ ball $R_\perp = 3.0$ via $\Pi_5$, 841 $V_4$-sites):**
   - Inertia ratios: **`0.2500 : 0.2500 : 1.0000`** for BOTH the hard 6D ball and the exponential window!
     Reason: $\Pi_5$ is an isometry for $q_5 = -5|P_1|^2 + 3|P_2|^2 + |P_3|^2$ (`CRY-1836`), NOT $E_8$'s
     Euclidean form, so in 3D $\tau$-space it stretches the $u_2$ axis ($s(n_4)$) by an exact factor of $2$
     (variance ratio $4:1:1$) relative to the $V_3$ plane.
   - Radial comparison: hard ball ($\langle r \rangle = 2.39$) gives `cos_1s = 0.8859`; exponential window
     $e^{-|y|/1.5}$ ($\langle r \rangle = 2.55$) gives `cos_1s = 0.8854` (`L1 = 0.4535`).
   - Area-weight cross-check at $R_\perp = 2.0$ vs 26,601 direct 6D points: $\langle r \rangle = 1.6242$ vs $1.6162$ (0.5%).
5. **Figures:** `forward_radial.svg`, `forward_slices.svg`.

## Verdicts on Predictions
- **F1:** **HELD** (exact ranks 2, 0 for $\Pi_5$ and 2, 3 for $v_{C_4}$).
- **F2:** **HELD** ($V_3$ stays flat/thin-slab under both $\Pi_5$ and $v_{C_4}$, even after 240-root smearing).
- **F3:** **PARTIALLY FAILED**: 3D lifting and strong anisotropy held (`0.003 : 0.517 : 1.000`), but the
  exponential screen weight achieved `cos_1s = 0.8901` (just under the predicted `0.90` threshold) because
  a 2D pancake has $P(r) \propto r$ near $r = 0$ rather than $r^2$.
- **F4:** **FAILED** on both isotropy and overlap: because $\Pi_5$ uses $q_5$ ($c_2 = 3$ vs $c_3 = 1$), the 6D
  isotropic $E_8$ ball projects to a $2:1:1$ prolate cigar in 3D $\tau$-space (inertia ratios `0.25 : 0.25 : 1.0`,
  not $> 0.7$), capping radial overlap at `0.885` (not $> 0.97$).

## Limits
- Bare / weighted static projections without a 3D Hamiltonian or metric rescaling; standard reflection order only.

