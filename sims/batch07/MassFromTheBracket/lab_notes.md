# A3 `MassFromTheBracket`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "mass from bracket Higgs background"` and `"Higgs background"`: 0 records.
- `.venv/bin/python scripts/seen.py "adjoint Higgs background mass"`: 0 lines holding most words.
- `.venv/bin/python scripts/registry.py find "lepton masses triangle 2/9 copies"` and `"lepton masses 2/9"`: 0 records.
- `.venv/bin/python scripts/seen.py "skew conference matrix copies"`: 0 lines holding most words.
- Prior records read: `CRY-827` (pairing $\pi$), `CRY-838` (12 neutral $(10,6)$ roots), `CRY-841` (up vs down root selection), `CRY-644` (skew copy block, singular values scale $m$, no 3 distinct masses), `CRY-647` (E12 symmetric 10), `CRY-852` (copies' tetrahedron), `spine/lepton-masses.md`.
- Free name check (`ls`): `sims/batch7/MassFromTheBracket` and `notes/batch7/MassFromTheBracket.md` did not exist.

## What is tested and why
1. **(a)** Put a constant background $h = \sum_{r \in \mathcal{H}_0^+} (c_r E_r + \bar c_r E_{-r})$ on one, three, and all six conjugate pairs of the 12 neutral colourless Higgs-shaped roots $\mathcal{H}_0 \subset (10,6)$. Compute the exact matrix of $\mathrm{ad}(h)$ on all 248 states: the $128$-dim matter block $M_+ \oplus M_-$ and the $120$-dim non-matter block.
2. **(b)** Replace the typed-in $\exp(-i m X)$ in the 1-particle walk by $\exp(-i X_h)$ built from the A3 mass matrix $M$ on the $1024$-dim matter space ($16 \times 64$), and test unitarity, $X_h U_0 = U_0^{-1} X_h$, and the exact mass shell $\cos\omega = \cos(\sigma_r)\cos(\phi_j(k))$ in 1D and 3D.
3. **(c)** Test whether any background $h$ on E8's neutral Higgs roots can give the charged-lepton mass ratios of `spine/lepton-masses.md` ($\delta = 2/9$).

## Predictions (written BEFORE running)
- **P1 (Matter block & skew symmetry):** $\mathrm{ad}(h)$ on the 128 matter roots maps $M_+ \leftrightarrow M_-$ strictly off-diagonally and decomposes into 8 independent $4\times 4$ copy blocks ($u_r, u_g, u_b, d_r, d_g, d_b, e, \nu$) matching $\pi$. Each $4\times 4$ copy block is skew-symmetric (up to copy-sign gauge), so its singular values come in equal pairs $(\sigma_1, \sigma_1, \sigma_2, \sigma_2)$ (or $(0, \sigma, \sigma)$ on 3 copies), matching `CRY-644`.
- **P2 (Non-matter spectrum):** On the 120 non-matter states, the photon wire $H_Q$ and all 8 gluons have **exact zero** eigenvalue under $\mathrm{ad}(h)$, while $W^\pm$, $H_Z$, and room/Higgs states mix and acquire nonzero eigenvalues.
- **P3 (Walk mass shell):** $W_h = \exp(-i X_h) U_0$ is unitary to $\le 10^{-14}$, obeys $X_h U_0 = U_0^{-1} X_h$, and its eigenphases match $\cos\omega = \cos(\sigma_r)\cos(\phi_j(k))$ to $\le 10^{-14}$ across all 1024 bands in both 1D and 3D.
- **P4 (Lepton mass ratios):** No background $h$ inside E8's 12 neutral Higgs roots can reproduce three distinct nonzero charged-lepton masses (nor the $\delta=2/9$ triangle ratios), because skew-symmetry forces degenerate singular-value pairs $(\sigma_1,\sigma_1,\sigma_2,\sigma_2)$ on 4 copies and $(0,\sigma,\sigma)$ on 3 copies.

## Results (`sims/batch7/MassFromTheBracket/run.py`, `results.json`)
- **(a) Bracket mass matrix on all 248 states:**
  - `ad(h)` is strictly off-diagonal between $M_+$ and $M_-$ (`mp_mp_zero = 0.0`, `mp_nonm_zero = 0.0`) and strictly Hermitian (`M_upper_eq_M64_dag_err = 0.0`).
  - Splits with `block_decomp_err = 0.0` into 8 independent $4\times 4$ copy blocks matching $\pi$ (`CRY-827`).
  - Each of the 6 neutral Higgs root pairs joins TWO disjoint pairs of copies (`{1,2}&{3,4}`, `{1,4}&{2,3}`, `{1,3}&{2,4}` — two pairs per partition), with up-type (`u, nu`) on one copy pair and down-type (`d, e`) on the complementary pair (`CRY-841`). E.g. for pair 0 `r0 = (-1,-2,-2,-3,-2,-2,-1,0)`, `e` is joined on `{3,4}` and `nu` on `{1,2}`.
  - Singular values of each $4\times 4$ copy block:
    - Single pair ($c=0.25$): `(0.25, 0.25, 0, 0)` (2 copies massive, 2 massless).
    - Three pairs ($c=0.2$): `(0.3236068, 0.3236068, 0.1236068, 0.1236068)` $= (\frac{\sqrt{5}\pm 1}{2})\times 0.2$.
    - Generic 6 real pairs: `(0.64941608, 0.64941608, 0.54403014, 0.54403014)`.
    - Generic 6 complex pairs: `(1.04371694, 1.04371694, 0.28743713, 0.28743713)`.
  - Gauge-aligned skew-symmetry: in the chiral copy gauge $D = \mathrm{diag}(1, 1, 1, -1)$ (accounting for copy 4 having opposite root height sign to copies 1–3), $(D B)^T = -(D B)$ holds to `0.0` across all 6 basis matrices.
  - Non-matter 120 states: `photon_norm = 0.0` and `gluon_max_norm = 0.0` (exact zero!), while `Z_norm = 0.3162` (single pair) / `1.0716` (6 pairs) and `W_max_norm = 0.25` (single pair) / `0.8472` (6 pairs), with 68 zero eigenvalues in the generic 6-pair case.
- **(b) Walk with A3 mass matrix ($1024$-dim matter space):**
  - `X_h` Hermitian error `0.0`.
  - 1D ($k = [0.73, 0, 0]$): unitarity error `8.88e-16`, `X_h U_0 = U_0^{-1} X_h` error `4.30e-16`, max `|\cos\omega - \cos(\sigma_r)\cos(\phi_j)|` across all 1024 eigenvalues = `2.15e-14`.
  - 3D ($k = [0.35, 0.62, 0.91]$): unitarity error `6.66e-16`, intertwine error `4.39e-16`, max shell error across all 1024 eigenvalues = `2.23e-14`.
- **(c) Charged-lepton mass ratios:**
  - Target (`spine/lepton-masses.md`, $\delta = 2/9$): $\sigma = (0.040350, 0.580212, 2.379438)$, squared ratios `1 : 206.7703 : 3477.4728`.
  - Over 1000 random complex backgrounds on all 6 neutral Higgs pairs, max $|\sigma_1 - \sigma_2| + |\sigma_3 - \sigma_4| = 3.22\times 10^{-15}$ (always 2 degenerate pairs, never 3 distinct masses). Restricted to copies 1–3, max smallest singular value is `5.58e-16` and nonzero pair split is `2.66e-15` (always `(0, \sigma, \sigma)`).

## Slips and fixes
- Initial check printed `skew_sym_err = 0.5` on raw `B` and `M_upper_eq_minus_M64_dag_err = 0.5` because (i) for Hermitian $h$, $\mathrm{ad}(h)$ is Hermitian (`M_upper = +M_64^dag`, err `0.0`), not skew-Hermitian, and (ii) the root-height sign flip $\sigma(\alpha)$ flips copy 4 relative to copies 1–3, so the skew-symmetric matrix is $D B$ with $D = \mathrm{diag}(1,1,1,-1)$ (`gauged_skew_sym_err = 0.0`). Both verified and fixed in `run.py`.

## Limits
- Exploration only (lead, not a result).
- Constant background $h$ is put in; nothing in E8 fixes the amplitudes $c_r$.
- E8's bracket alone reproduces `CRY-644`'s skew obstruction: getting three distinct lepton masses requires E12's symmetric copy-diagonal piece (`CRY-647`) or another symmetric ingredient outside E8's neutral Higgs roots.
