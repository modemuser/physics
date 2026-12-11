# run2249: backward pullback of hydrogen 1s and 2s onto the grid (Step 4, 11 Dec 2026)

Pulling hydrogen's 1s and 2s wavefunctions and densities back through the projections ($v_{C_4}$ and
$\Pi_5 = \Phi_5^{-1} \circ P_{V_4}$) onto the 5-fold quasicrystal screen $V_{5,1}$, the hexagonal grid $V_3$,
and the 240 roots of $E_8$ to see what pattern of $\chi$ they ask for.

## Searched first
Prior searches in `run2246` to `run2248` (`CRY-2077`, `CRY-2079`, `CRY-2087`, `CRY-NEW-4`, `CRY-NEW-5`, `CRY-NEW-6`).
- On file: forward 3D shapes and overlaps (`run2248`, `CRY-NEW-6`); hydrogen 1s, 2s, 2p on Fock's sphere (`CRY-2077`).
- Not on file: pulling 3D $\rho_{1s}, \rho_{2s}, \psi_{2s}$ backward through $v_{C_4}$ and $\Pi_5$ onto $V_{5,1}$,
  $V_3$, the 5 glue cosets, and the 7 standard-model root classes of $E_8$.

## Tested
1. **B1 (Direct pullback via $v_{C_4}$ onto $V_{5,1}$):** Sample $\rho_{1s}, \rho_{2s}, \psi_{2s}$ at
   $\mathbf{r}(x) = s_\tau(v_{C_4}(x))$ across the 301-site pure $A_4$ 5-fold quasicrystal ($a_B = 4.0$ and $8.0$ links),
   measuring angular Fourier modes and the 2s nodal curve.
2. **B2 (Inverse holon-smeared pullback $A\mathbf{w} = \boldsymbol{\rho}_H$ on $V_{5,1}$):** Solve regularized
   least squares $(A^T A + \lambda I)\mathbf{w} = A^T \boldsymbol{\rho}_H$ to test what screen weights recreate
   3D $\rho_{1s}$ and $\rho_{2s}$ along the cloud.
3. **B3 (Pullback via $\Pi_5$ onto $V_{5,1}$ glue cosets and $V_3$ hexagonal grid):** Compute glue-coset
   shares $W_k(1s), W_k(2s)$ ($k = 0..4$) and the 2D nodal structure on $V_3$ under $\Pi_5$ vs $v_{C_4}$.
4. **B4 (240-root 7-class pullback):** Mean $\rho_{1s}$ and $\rho_{2s}$ across the 7 count classes of `physics.labels`.
5. Standalone SVG figures: `pullback_V51_1s_2s.svg`, `pullback_V3_1s_2s.svg`.

## Predictions (written before running)
- **B1 (Elliptical nodal curve on $V_{5,1}$):** Pulling $\psi_{2s}$ back through $v_{C_4}$ onto $V_{5,1}$
  produces a central positive core and a negative outer ring separated by a closed elliptical nodal curve
  of axis ratio $\sigma_1 / \sigma_2 = 2.3740 / 1.7013 \approx 1.395$, with angular power concentrated in
  $m = 0$ and $m = 2$ (breaking 5-fold symmetry into 2-fold).
- **B2 (Signed weights in inverse pullback):** Reconstructing $\rho_{1s}$ on the 3D cloud succeeds with
  $R^2 > 0.95$ and nearly all non-negative screen weights, whereas $\rho_{2s}$ requires significant negative
  weights around the nodal trough to cancel the overlapping Gaussian holons.
- **B3 (Glue-coset shares and $V_3$ pullback):** Under $\Pi_5$, coset $k = 0$ (containing the origin $y = 0$)
  carries the largest share of 1s while $k \ne 0$ carries a larger share of 2s than 1s. On $V_3$, $\Pi_5$ gives
  a circular 2s nodal ring (zero $m = 2$ anisotropy), whereas $v_{C_4}$ gives an elliptical $\sqrt{2}:1$ nodal ring.
- **B4 (7-class $\chi$ census):** Under $\Pi_5$, the 20 movers (`r = 0`) take the maximum 1s density while
  charged classes spread over nonzero radii; under $v_{C_4}$, the classes split by $r(\mathbf{r}(a))$.

## Results [computed, reproducible 0 diff on rerun]

1. **B1 (Direct pullback onto $V_{5,1}$ via $v_{C_4}$, `pullback_V51_1s_2s.svg`):**
   - At $a_B = 4.0$ links: `71` inner positive sites and `226` outer negative sites, separated by an exact
     elliptical nodal curve of semi-axes $(3.3698, 4.7023)$ (axis ratio `1.3954`).
   - Angular Fourier spectrum ($r \in [2.0, 6.5]$): for $\rho_{1s}$: `m=0: 0.8096, m=2: 0.0558, m=10: 0.1220`;
     for $\psi_{2s}$: `m=0: 0.2864, m=2: 0.4466, m=10: 0.2153` (10-fold quasicrystal lattice symmetry carries
     12% to 22% of the angular power beside the $m = 2$ distortion).
   - At $a_B = 8.0$ links: `261` inner positive and `40` outer negative sites, nodal semi-axes $(6.7396, 9.4046)$.
2. **B2 (Inverse holon-smeared pullback $A\mathbf{w} = \boldsymbol{\rho}_H$ on $V_{5,1}$, $\sigma = 1.8$, $\lambda = 10^{-2}$):**
   - $R^2$ on 3D cloud: `0.9836` ($\rho_{1s}$, $a_B = 4$), `0.9789` ($\rho_{2s}$, $a_B = 4$), `0.9909` ($\psi_{2s}$,
     $a_B = 4$), `0.9916` ($\rho_{1s}$, $a_B = 8$), `0.9941` ($\rho_{2s}$, $a_B = 8$).
   - **Negative weights appear even for $\rho_{1s}$:** `w_min / w_max = -0.1704` (`neg_weight_frac = 0.4252`)
     at $a_B = 4$ and `-0.1396` (`0.2359`) at $a_B = 8$, because deconvolving overlapping Gaussian holons requires
     oscillatory weights.
3. **B3 (Glue-coset shares under $\Pi_5$ and hexagonal $V_3$ pullback, `pullback_V3_1s_2s.svg`):**
   - Glue cosets inside $|y|_{V_4} \le 4$: at $a_B = 1.5$, 1s shares are `{0: 0.2098, 1: 0.2002, 2: 0.1949, 3: 0.1949, 4: 0.2002}`,
     and 2s shares are `{0: 0.2209, 1: 0.1989, 2: 0.1907, 3: 0.1907, 4: 0.1989}` (at $a_B = 8.0$: `{0: 0.2192, ...}`).
   - $V_3$ hexagonal grid: under $\Pi_5$ ($a_B = 2.0$), `m=2` is **`0.0000`** (exact circular nodal ring; only
     hexagonal harmonics $m = 0, 6, 12$ appear); under $v_{C_4}$ ($a_B = 4.0$), `m=2` is `0.3079` for $\psi_{2s}$.
4. **B4 (240 roots by 7 standard-model count classes):**
   - Under $\Pi_5$: `(18, 12)` (`nu^c/singlet` movers at $r = 0$ + `u^c`) has smallest mean radius `0.6000`
     and largest $\rho_{1s}$; `(16, 14)` and `(24, 6)` tie at `0.8660`; `(0, 30)` (`W`) is widest at `2.5981`.
   - Under $v_{C_4}$: `(24, 6)` (`e^c`, the five places and opposites) sits closest to the origin (`mean_r = 1.4601`).

## Verdicts on Predictions
- **B1:** **HELD** (closed elliptical nodal curve of ratio `1.3954`, $m = 0$ and $m = 2$ dominant, plus notable
  $m = 10$ quasicrystal modulation).
- **B2:** **PARTIALLY FAILED**: $R^2 > 0.978$ held, but $\rho_{1s}$ did NOT stay non-negative (`neg_weight_frac = 0.24`
  to `0.43` due to Gaussian deconvolution ringing).
- **B3:** **MIXED**: $k = 0$ is largest for 1s and $V_3$ gave exact circular (`m=2 = 0`) vs elliptical (`m=2 = 0.308`)
  nodal rings, **FAILED** on 2s pushing more share into $k \ne 0$ (at $a_B = 1.5$, `k=0` takes `0.2209` of 2s vs
  `0.2098` of 1s because the 2s node sits near the $k = 1, 4$ radius).
- **B4:** **HELD** (clear radial separation of the 7 classes under $\Pi_5$, and $e^c$ closest under $v_{C_4}$).

## Limits
- Static spatial pullbacks only; no Hamiltonian or dynamical amplitude rule.

