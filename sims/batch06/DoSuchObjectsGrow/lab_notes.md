# B4 `DoSuchObjectsGrow` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "linear stability 70 kinds Jeans growth pairing"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "DoSuchObjectsGrow"` -> 0 hits.
- Inspected `sims/run1795/run.py` (`CRY-919`), `sims/batch6/ReadingWeight/results.json` (B3), and `Physics/SpaceTime/StillShadow.lean` (B1).
- `ls sims/batch6/DoSuchObjectsGrow notes/batch6/DoSuchObjectsGrow.md`: both free.

## Tested, and why
Test whether objects extended along a pairing $V_\sigma$ (run 1795) grow spontaneously by gravitational Jeans instability from an even start across all $70$ kinds (equal background density $\rho_0$, sound speed $c_s$), each kind pulled by its own count ($1$) and reading every other kind through shared places with weight $w$ (both uniform $w$ and B3's link-based $w_k = w \cdot k/4$). Compute exact growth rates $\gamma(k_A)$ across wavevectors $K \in \mathbb{R}^8$ localized in our 3D space ($k_A > 0$) for:
- Purely localized modes ($K_{\rm outside} = 0$);
- 1D-extended modes ($K \perp w_A, n_4 - n_5$);
- 4D non-pairing modes ($K \perp w_A, n_4 - n_j$);
- Pairing modes ($K \perp \mathbb{R} w_A + V_\sigma$);
- Random / generic localized $K$ (including sheet/filamentary $K$ where $k_A$ sits along special symmetry directions).

## Predictions (written BEFORE computing)
1. **Exact Jeans coupling for all 70 kinds:** For a plane wave $e^{i K \cdot X}$ with frequency $\Omega_B(K) = K \cdot w_B$ in kind $B$'s rest direction and 3D spatial wavevector squared $k_B^2(K) = \sum_{j \in B} (K_j - \bar{K}_B)^2$, each kind $B$ obeys
   $$\big((\gamma + i\,\Omega_B)^2 + c_s^2 k_B^2\big)\,\delta_B = 4\pi G \rho_0 \sum_C W_{BC}\,\frac{k_B^2}{k_C^2}\,\delta_C.$$
   (Modes with $k_B = 0$ are spatially uniform in $B$ and exert no Jeans force in $B$.)
2. **Which disturbances grow:**
   - Any kind $B$ with $\Omega_B(K) \neq 0$ oscillates/streams at relativistic frequency $|\Omega_B| \sim c k_A \gg \sqrt{4\pi G \rho_0}$, suppressing its response as $O(G\rho_0 / \Omega_B^2) \to 0$. Thus **only the static subset $\mathcal{S}(K) = \{B : \Omega_B(K) = 0\}$ grows coherently**.
   - Generic localized modes ($K_{\rm outside} = 0$): only `ours` is static ($1$ kind), giving single-kind Jeans growth $\gamma^2 = 4\pi G \rho_0 - c_s^2 k_A^2$.
   - 1D-extended ($n_4 - n_5$): `2` static kinds, $\gamma^2 = 4\pi G \rho_0 (1 + w) - c_s^2 k_A^2$.
   - 4D non-pairing ($n_4 - n_j$): `5` static kinds, $\gamma^2 = 4\pi G \rho_0 (1 + 4w) - c_s^2 k_A^2$.
   - **Pairing ($V_\sigma$):** `16` static kinds, ALL with **identical $k_B^2 = k_A^2$** (`CRY-919` / B1). Thus under uniform $w$, pairings have the **strictly fastest growth rate** $\gamma^2 = 4\pi G \rho_0 (1 + 15 w) - c_s^2 k_A^2$ (and smaller Jeans scale $k_{J,16} = k_{J,1}\sqrt{1 + 15 w}$!). Under B3's link-based $w_k = w \cdot k/4$, the $16$-kind eigenvalue is $1 + w(4\cdot\frac{3}{4} + 6\cdot\frac{2}{4} + 4\cdot\frac{1}{4}) = 1 + 7w$, still beating non-pairing localized modes!
## Results, slips, and limits
- **Script bug / prediction-framing discovery (diagnosed and corrected):** Originally `localized` was coded as `K[4..7] = 0`, which is NOT genuinely localized in 8D — it is a **4D outside slab** (constant along all 4 outside links `{4,5,6,7}`). That forces 6 streaming kinds `{i, j} U {a, b}` (`a,b in {4..7}`) to share the identical streaming frequency $\Omega = c_{\rm rel}(K_i + K_j)$, forming a co-moving streaming Jeans cluster at `gamma = 1.662` (`Im = -88.5`) at `c_rel = 100`, even though `ours` itself only grows at `0.975` (`gamma_ours = 0.9746` at `c_rel = 1000`). Replacing that with `generic_localized` (generic non-degenerate `K[4..7]`) separates all streaming frequencies cleanly and gives `gamma_ours = 0.9737` (`<= sqrt(1 - cs^2 k^2)`, `gamma_max = 0.9956`).
- **Exact growth rates (`w = 0.36`, `cs^2 = 0.05`, `k_A = 1.0`, `c_rel = 100` and `1000`):**
  - Uniform coupling `w = 0.36`:
    - `generic_localized` (`n_stat=1, top_ev=1.00`): `gamma_ours = 0.9480` (`c_rel=100`) / `0.9737` (`c_rel=1000`), `gamma_max = 0.9956`.
    - `outside_slab_K47_0` (`n_stat=1, top_ev=1.00`): `gamma_ours = 0.9746` (`c_rel=1000`), streaming 6-kind slab `1.6712` (`Im != 0`).
    - `1D_n4_n5` (`n_stat=2, top_ev=1.36`): `gamma_ours = 1.1223` (`c_rel=100`) / `1.1443` (`c_rel=1000`).
    - `4D_n4_nj` (`n_stat=5, top_ev=2.44`): `gamma_ours = 1.5411` (`c_rel=1000`), 10-kind streaming block `2.0554` (`Im != 0`).
    - **`pairing_id` (`n_stat=16, top_ev=6.40`):** `gamma_ours = gamma_max = 2.5062` (`c_rel=100`) / **`2.5198` (`c_rel=1000`)**, exact zero frequency (`Im = -2e-12`), equal `1/sqrt(16) = 0.250` amplitude across all 16 pairing kinds — **strictly fastest** (2.59x faster than `generic_localized`).
  - B3 link-based coupling `w_k = w * k/4`:
    - `generic_localized` (`top_ev=1.00`): `gamma_ours = 0.9680` (`100`) / `0.9744` (`1000`).
    - `1D_n4_n5` (`top_ev=1.27`): `gamma_ours = 1.0982` (`100`) / `1.1045` (`1000`).
    - `4D_n4_nj` (`top_ev=2.08`): `gamma_ours = 1.4239` (`1000`).
    - **`pairing_id` (`top_ev=3.52`):** `gamma_ours = gamma_max = 1.8580` (`100`) / **`1.8627` (`1000`)**, **strictly fastest** (1.91x faster than `generic_localized`).
- **Wave-number and detuning behaviour:** Under `k_A in {0.5, 1, 2, 4, 8}`, `pairing_id` stays unstable well past the single-kind Jeans cutoff (`k_A = 4.0`: `pairing_id` still grows at `2.3655` uniform / `1.6489` link-based vs `0.4337` for `generic_localized`, and at `k_A = 8.0` where `generic_localized` is Jeans-stable at `gamma_ours ~ 0`, `pairing_id` still grows at `1.7885` uniform / `0.5654` link-based!). Off-pairing detuning `delta_off` drops growth from `2.5062` (`delta=0`) -> `2.4008` (`0.005`) -> `2.0998` (`0.01`) -> `1.3977` (`0.02`, hitting the 4-kind residual subspace since the detuning vector had pairwise cancelling sums). Maximum across `500` random `K` at `c_rel=100` was `1.4705` (accidental near-resonance of 2 streaming kinds, well below `2.5062`).
- **Limits:** Linear stability in continuum $\mathbb{R}^8$ around a uniform equal-density background only. In an even start across continuous $K \in \mathbb{R}^8$, any single pairing hyperplane $K \perp V_\sigma$ has relative phase-space thickness $\Delta K_\perp \sim \gamma_J / c$, so while pairing modes strictly maximize the growth rate, whether they dominate total variance from isotropic noise depends on the tiny ratio $\gamma_J / c$ unless power already sits on the static hyperplanes.
