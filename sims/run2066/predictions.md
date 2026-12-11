# Run 2066 Predictions (Written Before Writing or Running `run.py`)

**Goal:** Test fixing the `N_\nu = 3` (`CRY-1695` / `B 46`) foundation in the full `40x40` neutral block `L^0(10) + \bar{L}^0(10) + S_{20}(20)` by letting `m_{4X}` act in the true `E_8` adjoint on BOTH the `6` cross `L^0 <-> \bar{L}^0` pairs AND the `12` cross movers in `S_{20}`, then testing the resulting decoupled `8x8` neutral block (`P_{cp} + P_0` in `L^0+\bar{L}^0` and `P_{cp}/P_0` in `S_{20}`) for `N_\nu = 3`, `v_0`, PMNS, `r_{21/31}`, and full `5p_A` `chi2` (with and without `c_{25}`, `c_{18} H_{18}`, and `(M2, xi_u, c25, au, ad)` re-optimization).

**Labeling & Conventions:** `tick_frame_label` (`{1, 2, 3, 4, X}`), standard Coxeter order `std_ord` (`\tilde{g}_8` invariance across standard and bipartite orders already established in `CRY-1781` / `CRY-1785`), `N_sym` Mercator modem, `max_place` mirror weights, `get_sm_3L_Mt(1e16, True)` and `SIGMA17_PDG` from `sims/run2057/run.py` strictly as a guide.

## Explicit Pre-Run Predictions

1. **Part 1 — Full `40x40` Adjoint `m_{4X}` Block Rank & Spectrum:**
   - **P1a (Ranks):** On `L^0(10) + \bar{L}^0(10)`, `M_{4X}^{(20)}` has exact rank `12` (pairing the `6` cross `k4 <-> kX` states of `L^0` and `\bar{L}^0`). On `S_{20}(20)`, `M_{4X}^{(ss)}` has exact rank `12` (pairing the `12` cross movers `(k,4), (4,k), (k,X), (X,k)` for `k=1,2,3`, while leaving the `6` `P_{cp}` movers and `2` `P_0` movers `(4,X), (X,4)` untouched). Hence the full `40x40` `M_{4X}^{(40)}` block will have exact **rank `24`** (`16` zero modes: `8` in `L^0+\bar{L}^0` and `8` in `S_{20}`).
   - **P1b (`\Lambda_{4X}` Scaling):** As `\Lambda_{4X}` goes `0 -> 1e4 -> 1e12`, `M_{40}(\Lambda_{4X})` will maintain full rank `40` (or `<= 40` depending on `B_{0, 8x8}` and `M_{ss, 8x8}` invertibility) with `24` singular values growing linearly as `O(\Lambda_{4X})` and `16` light singular values staying `O(1)` (or smaller if `B_{0, 8x8}` / `M_{ss, 8x8}` has zero modes).
   - **P1c (Open / Unknown):** We do NOT know prior to running whether the `8x8` block `M_{ss, 8x8}` and `B_{0, 8x8}` restricted to `P_{cp} + P_0` are full-rank `8`, or whether `P_0 = {4, X}` decouples from `P_{cp}` in `B_{0, 8x8}` and `M_{ss, 8x8}` (since `{4, X}` and `{i, j} \subset {1, 2, 3}` are disjoint).

2. **Part 2 — Decoupled `8x8` Sector at `\Lambda_{4X} = 1e6` and `\Lambda_{4X} \to \infty`:**
   - **P2a:** Decoupling BOTH `12` cross `L^0/\bar{L}^0` states AND `12` cross `S_{20}` movers will cleanly enforce `N_\nu = 3` (`6` cross `L^0` states lifted by `O(\Lambda_{4X})`), AND will yield an `8x8` effective matrix `M_{\text{eff}}^{(8\times 8)}` distinct from `run2064`'s `M_{00}` (which integrated out the full `20x20` `M_{ss}` with `O(1)` cross movers).
   - **P2b:** At fixed `5p_A` parameters (`c_{25} = 0.535474`), we predict `r_{21/31}`, `(s^2_{12}, s^2_{23}, s^2_{13})`, `v_0` (`Schur eig0`), and `chi2_{5pA}` will all shift strongly away from `2.714` (`chi2 >> 100`), because `5p_A`'s `v_0` and `U_\nu` depended on cross-mover mediation.

3. **Part 3 — Recovering PMNS (`chi2 < 20`) with `N_\nu = 3` on the Decoupled `8x8` Block:**
   - **P3 (Open / Unknown):** We do NOT know prior to running whether scanning `c_{25}`, adding `c_{18} H_{18}` in `H_\nu`, and refitting `(M_2, \xi_u, c_{25}, a_u, a_d)` on the decoupled `8x8` neutral block can recover `chi2 < 20` with `N_\nu = 3` satisfied, OR whether decoupling the `12` cross `S_{20}` movers structurally breaks `v_0` (e.g. losing `P_0` support in `v_0`) or `U_\nu` mixing so that `chi2` stays `>> 20`.
