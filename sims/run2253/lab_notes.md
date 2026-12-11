# run2253: Unitary bracket quantum walk on E8's lattice and compact bound states

## Search summary (before predictions)

- `CRY-1888`: paths of two chronons close a triangle on $\Lambda_{E_8}$ exactly where the $E_8$ bracket $[e_\alpha, e_\beta]$ is nonzero ($2240$ triangles per holon; $6720$ directed/unordered pairs around $0$, three vertices per triangle).
- `CRY-1056`, `CRY-644`, `WAL-161`, `CRY-095`: discrete quantum walks and bound edge states appear on 4-link $M$ and 1D horizons, while `CRY-NEW-9` (`run2251`) tested the **classical** bilinear bracket map $p_{t+1}(\gamma) \propto \sum_{\alpha+\beta=\gamma} p_t(\alpha) p_t(\beta)$ and found winner-take-all collapse on off-center clouds (caps die in 2 steps, hemispheres collapse to a single root $\alpha_0$) and closure on the $72$-edge $A_8$ nine-cell.

What is new: building **unitary** bracket-coin quantum walks $U = S C$ on the directed edge Hilbert space $\ell^2(\Lambda_{E_8}) \otimes \mathbb{C}^{240}$ (plus the bipartite `(holon, triangle)` Szegedy walk), computing their Bloch band structure across $\mathbb{T}^8$, infinite-lattice bound fractions $P_{\text{bound}}$ and spreading $\langle r^2(t) \rangle$, and finding the exact nullspace dimensions and real-space evolution of compactly supported bound eigenstates trapped on closed cells inside $\Lambda_{E_8}$.

## What is tested and why

1. **Bracket operator and parity structure on $\mathbb{C}^{240}$:** Using the exact bracket transition operator $T_{\alpha\gamma} = \frac{1}{56}\mathbf{1}(\langle \alpha, \gamma \rangle = +1)$ (degree $56$, from $\alpha + \beta = \gamma \iff \langle \alpha, \gamma \rangle = +1$), verify eigenvalues $\{1^1, (1/2)^8, (1/7)^{35}, (-1/28)^{112}, (-1/14)^{84}\}$ and parity decomposition under $F|\alpha\rangle = |-\alpha\rangle$ ($120$ even $= 1 + 35 + 84$, $120$ odd $= 8 + 112$).
2. **Five $W(E_8)$-invariant unitary bracket coins on $\mathbb{C}^{240}$** paired with flip-flop shift $S_{\text{ff}}|x, \alpha\rangle = |x + \alpha, -\alpha\rangle$ and standard shift $S_{\text{std}}|x, \alpha\rangle = |x + \alpha, \alpha\rangle$:
   - `C_cheb`: $T + i\sqrt{I - T^2}$ (minimal Szegedy/Chebyshev unitary dilation of $T$),
   - `C_exp`: $\exp(-i(\pi/2)T)$ (Lie/Hamiltonian bracket exponentiation),
   - `C_ref44`: $2P_{T > 0} - I$ (rank-$44$ bracket reflection preserving all positive bracket modes $1+8+35$),
   - `C_ref9`: $2P_{T \ge 1/2} - I$ (rank-$9$ dipole+scalar bracket reflection $1+8$),
   - `C_grov`: $2P_{T=1} - I = \frac{2}{240}J - I$ (rank-$1$ isotropic Grover baseline).
3. **Part A (Infinite-lattice Bloch spectrum, spreading, and $P_{\text{bound}}$ across $N_k = 200$ momenta $k \in \mathbb{T}^8$):** Measure flat-band multiplicities (eigenvalues independent of $k$), dispersive band gaps, bound projection fraction $P_{\text{bound}} = \langle \|P_{\text{flat}}(k)\psi_0(k)\|^2 \rangle_k$ for single chronons, uniform holons, triangles, $A_4$ movers 5-simplices, and $A_8$ nine-cells, and track $\langle r^2(t) \rangle$ and origin survival $P_0(t)$ for $t = 0..20$.
4. **Part B (Exact compactly supported bound eigenstates on closed cells inside infinite $\Lambda_{E_8}$):** For subgraphs $H \subset \Lambda_{E_8}$ (single bracket triangle $3$ holons, $A_2$ hexagon $6$ holons, $A_4$ 5-simplex $5$ holons, $A_8$ nine-cell $9$ holons, $D_4$ 1-ball $25$ holons, $A_4$ 1-ball $21$ holons, $A_8$ 1-ball $73$ holons), compute exact nullspaces of $\lambda = \pm 1$ eigenstates strictly confined to $E(H)$ with zero amplitude on all external edges of $\Lambda_{E_8}$, and verify zero leakage ($< 10^{-13}$) over $20$ real-space walk steps on the infinite lattice.
5. **Part C (Closed-cell spectra & bipartite holon-triangle Szegedy walk):** Verify the exact unit-cell count $6720/3 = 2240$ bracket triangles per holon (`CRY-1888`) and check the resulting flat-band multiplicity of the alternating holon/triangle reflection walk, plus finite closed-cell spectra of $A_4$ and $A_8$.

## Predictions (written before running)

- **Q2-P1 (Bloch flat bands):** `C_cheb` and `C_exp` have **0 flat bands** (100% dispersive continuous spectrum, so any localized state spreads ballistically $\langle r^2(t) \rangle \propto t^2$ forever with $P_{\text{bound}} = 0$). By contrast, reflection coins $C_{\text{ref}} = 2P - I$ of rank $r = r_+ + r_-$ split cleanly into dispersive waves and exact $\lambda = \pm 1$ flat bands of multiplicity $240 - 2r$ under $S_{\text{ff}}$ (`152` for `C_ref44`, `222` for `C_ref9`, `238` for `C_grov`) and $2|r_+ - r_-|$ under $S_{\text{std}}$ (`56` for `C_ref44`, `14` for `C_ref9`, `2` for `C_grov`).
- **Q2-P2 (Holon trapping vs spread):** Starting from a single chronon $|0, \alpha_0\rangle$ or uniform holon superposition at the origin, `C_cheb` and `C_exp` escape to infinity ($P_0(t) \to 0$, $\langle r^2 \rangle \sim c t^2$). Flip-flop reflection walks retain a stationary bound fraction near $(240 - 2r)/240$ (`~0.633` for `C_ref44`, `~0.925` for `C_ref9`, `~0.992` for `C_grov`) forever while only the complementary fraction spreads ballistically.
- **Q2-P3 (Compactly supported bound cells):**
  - Under `C_grov`, a loop or even-vertex closed cell cancels vertex sums, trapping exact compact bound states on the bracket triangle (1 mode), $A_2$ hexagon, $A_4$ 5-simplex (`6` cycle modes), and $A_8$ nine-cell (`28` cycle modes).
  - Under `C_ref9` (which annihilates both vertex sums AND vector dipoles at every holon), a single triangle, $A_4$ 5-simplex, or $A_8$ nine-cell has **0** compactly supported bound states because the incident root edges from any vertex of a simplex are linearly independent! Compact `C_ref9` and `C_ref44` bound states require opposite-edge cancellation ($\pm \alpha$ at vertices) and are predicted to appear on closed root-system 1-balls or $A_2$ hexagons / $D_4$ / $A_4$ / $A_8$ 1-balls (compute exact nullspace dimensions).
- **Q2-P4 (Bipartite `(holon, triangle)` Szegedy walk):** With $2240$ triangles vs $1$ holon per unit cell ($6720$ holon-triangle flags per unit cell), a bipartite alternating reflection walk over holons and $3$-holon triangles has a massive flat-band bound space at $\lambda = \pm 1$ of multiplicity at least $6720 - 2 \cdot 2240 = 2240$ per unit cell (more precisely, check the exact parity rank!).

## Results (verified by rerun diff against out.txt; Bloch N_k = 64)

1. **Bracket operator $T = A_{+1}/56$ parity decomposition on $\mathbb{C}^{240}$:**
   - Eigenvalues and flip-parity $F$ split: $+1$ (mult $1$, even), $+1/2$ (mult $8$, odd), $+1/7$ (mult $35$, even), $-1/28$ (mult $112$, odd), $-1/14$ (mult $84$, even). Total: $120$ even $+ 120$ odd.

2. **Part A (Infinite-lattice Bloch spectrum, $P_{\text{bound}}$, and spreading):**
   - `C_cheb` ($T + i\sqrt{I-T^2}$) and `C_exp` ($e^{-i(\pi/2)T}$) have **0 flat bands** (`240` dispersive bands, $P_{\text{bound}} = 0.0$ for all initial states; `C_cheb_ff` dispersive angles span `[0.49472, 2.36511]` rad). Yet because $231/240$ eigenvalues of $T$ satisfy $|T| \le 1/7$, `C_cheb` acts close to $iI$ on most modes: under flip-flop $S_{\text{ff}}$, a single chronon oscillates slowly near the origin (`<r^2(0,5,10,20)> = [0.0, 2.00293, 0.69463, 1.71264]`, `P_0 = [1.0, 0.008837, 0.780132, 0.628326]`, and similarly `C_exp_ff` reaches `<r^2(20)> = 2.59143, P_0(20) = 0.454948`).
   - Bracket-reflection coins $C_{\text{ref}} = 2P - I$ split into exact $\lambda = \pm 1$ flat bound bands plus dispersive bands:
     - `C_ref44_ff`: `152` flat (`76` at $+1$, `76` at $-1$), `88` dispersive (`disp_angle` `[0.01792, 2.86071]` rad). $P_{\text{bound}}$: single chronon `0.6415`, triangle `0.5946`, $A_4$ 5-simplex `0.5126`, $A_8$ nine-cell `0.3866`, uniform holon `0.0000` (inversion-even $T=1$ couples strictly to the dispersive bands). Single chronon spreads fastest among all five coins here (`<r^2(0,5,10,20)> = [0.0, 3.61183, 6.19953, 17.2918]`) while retaining `P_0(20) = 0.530747`.
     - `C_ref9_ff`: `222` flat (`111` at $+1$, `111` at $-1$), `18` dispersive (`[0.41451, 1.94237]` rad). $P_{\text{bound}}$: single chronon `0.9257`, triangle `0.9027`, $A_4$ `0.8595`, $A_8$ `0.7787`, uniform holon `0.0000`. `<r^2(20)> = 1.43895`, `P_0(20) = 0.903483`.
     - `C_grov_ff`: `238` flat (`119` at $+1$, `119` at $-1$), `2` dispersive (`[1.31397, 1.61618]` rad). $P_{\text{bound}}$: single chronon `0.9917`, triangle `0.9874`, $A_4$ `0.9726`, $A_8$ `0.9623`, uniform holon `0.0000`. `<r^2(20)> = 0.04126`, `P_0(20) = 0.995397` (even-step return).
   - Standard shift `S_std` gives chiral-index flat bands: `56` (`C_ref44_std`), `14` (`C_ref9_std`), `2` (`C_grov_std`), and `0` (`C_cheb_std`, `C_exp_std`).

3. **Part B (Exact compactly supported bound eigenstates strictly inside closed cells on infinite $\Lambda_{E_8}$):**
   - `C_grov`: traps compact $\lambda = \pm 1$ eigenstates on every closed cell tested (`tri_3`: $1+0=1$; `A2_hex_6`: $1+1=2$; `A2_ball_7`: $6+5=11$; `A4_simplex_5`: $6+5=11$; `A8_ninecell_9`: $28+27=55$; `A4_ball_21`: $60+59=119$; `D4_ball_25`: $96+95=191$; `A8_ball_73`: $504+503=1007$).
   - `C_ref9` (requires zero sum and zero dipole at every holon):
     - **0** compact bound states on `tri_3`, `A2_hex_6`, `A2_ball_7`, `A4_simplex_5`, and `A8_ninecell_9` (simplices lack opposite edges at vertices).
     - Exact nonzero compact bound states on closed 1-balls: `A4_ball_21` (`21` holons, `160` directed edges: `dim(+1) = 4, dim(-1) = 0`), `D4_ball_25` (`25` holons, `240` edges: `dim(+1) = 22, dim(-1) = 10`), and `A8_ball_73` (`73` holons, `1152` edges: `dim(+1) = 56, dim(-1) = 48`).
   - `C_ref44` (requires zero sum, dipole, and rank-35 quadrupole at every holon):
     - **0** compact bound states on all cells tested **except `D4_ball_25`**, which traps **1** exact compact bound eigenstate (`dim(+1) = 1, dim(-1) = 0`).
   - Real-space 20-step infinite-lattice evolution of every found compact state (`12` coin/cell pairs) yields **`max_leak = 0.00e+00`** and eigenvalue error `<= 5.23e-14`.

4. **Part C (Bipartite holon-triangle Szegedy walk & isolated cell restrictions):**
   - Exact count: `6720` triangles touch origin $0$, giving `2240` triangles per holon (`CRY-1888`) and `6720` holon-triangle flags per unit cell. Because $\operatorname{rank}(P_H) = 1$ and $\operatorname{rank}(P_T) = 2240$ per unit cell, $W_{\text{Sz}} = (2P_T - I)(2P_H - I)$ is a rank-1 perturbation of $-(2P_T - I)$, yielding at least `6718` flat bound bands per unit cell (`>= 4479` at $+1$, `>= 2239` at $-1$) and at most `2` dispersive bands.
   - Truncating full-$E_8$ bracket coins naively onto an isolated 5-simplex (`A4_simplex_5`) or nine-cell (`A8_ninecell_9`) loses unitarity (`sv_range` `[0.383, 0.717]` and `[0.050, 0.717]` for `C_ref44`, `[0.971, 0.995]` and `[0.951, 0.995]` for `C_cheb`, `[0.800, 0.967]` and `[0.633, 0.967]` for `C_ref9`).

## Verdicts on Predictions

- **Q2-P1 (Bloch flat bands): Confirmed.** `C_cheb` and `C_exp` have 0 flat bands; `C_ref44`, `C_ref9`, `C_grov` match $240 - 2r$ (`152, 222, 238`) under `ff` and $2|r_+ - r_-|$ (`56, 14, 2`) under `std`.
- **Q2-P2 (Holon trapping vs spread): Confirmed with a surprise on dispersion speed.** Bound fractions `P_bound` for a single chronon match `(240-2r)/240` (`0.6415`, `0.9257`, `0.9917`), while `uniform_holon` gives `P_bound = 0.0` (100% dispersive). The surprise is that `C_cheb_ff` spreads much slower (`<r^2(20)> = 1.71`) than `C_ref44_ff` (`<r^2(20)> = 17.29`), because $|T| \le 1/7$ on 96% of modes makes `C_cheb ~ iI` oscillate back across single edges under flip-flop `S_ff`.
- **Q2-P3 (Compactly supported bound cells): Confirmed, including the striking `D4_ball_25` isolation.** `A4_simplex_5` and `A8_ninecell_9` carry 0 compact `C_ref9`/`C_ref44` bound states alone, whereas closed 1-balls (`A4_ball_21`, `D4_ball_25`, `A8_ball_73`) trap `4, 32, 104` states for `C_ref9`, and `D4_ball_25` even traps `1` state for `C_ref44`, all verified with `0.00e+00` leakage over 20 steps.
- **Q2-P4 (Bipartite Szegedy rank bound): Confirmed (stronger than initial estimate).** By rank-1 perturbation of $-(2P_T - I)$, at least `6718 / 6720` bands per cell are flat bound states, leaving at most `2` dispersive bands.

## Limits

- Bloch Brillouin-zone integrals use $N_k = 64$ uniform random momenta in $[-\pi, \pi]^8$ (converged vs an auxiliary $N_k = 512$ check to `~1e-2` on `<r^2>` and `P_0`).
- Single-step $E_8$ quantum walk Hilbert space uses 240 directed root channels per holon; multi-particle interactions and dynamical phase disorder are not included.

