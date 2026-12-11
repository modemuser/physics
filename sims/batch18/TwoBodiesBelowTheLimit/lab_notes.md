# Lab notes — B8 `TwoBodiesBelowTheLimit`

**Spine section:** `The limit u to 1`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) 3D BCC lattice ($L = 32$, $2 \times 32^3 = 65{,}536$ vertices) with fixed uniform spherical sources of radius $R = 4.0$, $M/R \in \{0.6, 0.8, 0.98, 1.2\}$, separations $d/R \in \{4, 3, 2.5, 2, 1.5, 1, 0.5, 0\}$; (2) `CRY-775` steady-state scattering with linear two-body Dirichlet far boundary; (3) cap rules at $u = 1$ ($Q = B = 30$): `pass_on`, `refuse`/`reflect`, and `clip`.

## Searched first
- `.venv/bin/python scripts/registry.py find "two uniform" "cap"`: returned `CRY-1232` (`run 1893`: linear sum of two uniform spheres, where $u_{\text{sum}} = 1$ first appears).
- `.venv/bin/python scripts/seen.py "Brill-Lindquist" "two-body initial data"`: 0 hits.
- `SPINE-INDEX.md` block `The limit u to 1`: `CRY-739`, `CRY-791`, `CRY-1232`, `CRY-1233`.
- Checked `ls sims/batch18/TwoBodiesBelowTheLimit` and `notes/batch18/TwoBodiesBelowTheLimit.md` free.

## What is tested and why
Run 1893 (`CRY-1232`) summed the linear fields of two uniform stars without applying the cap $u \le 1$ ($\alpha \ge 0$). Here we solve the steady state of `CRY-775` on the 3D BCC lattice with counts capped at $B$ (`u <= 1`) across $M/R \in \{0.6, 0.8, 0.98, 1.2\}$ and $d/R = 4..0$, comparing `pass_on`, `refuse`/`reflect`, and `clip` against the linear sum (`run 1893`), measuring the shape, volume, and surface area of the nearly-full region ($u \ge 1 - 2/B$) against $16\pi (2M)^2$ and $2 \times 16\pi M^2$, and checking whether the far-field active mass $M_{\text{far}}$ stays $2M$ (`pass_on`) or drops (`clip`).

Known relative (`known, from memory`): time-symmetric two-body initial data of general relativity in isotropic coordinates (Brill-Lindquist), where conformal factors superpose linearly in vacuum outside point throats/sources and a common apparent horizon encloses both once separation falls below a critical threshold. The lattice adds the discrete cap at $u = 1$ inside extended uniform sources.

## Predictions (written BEFORE running)
- **P1 (Linear match below cap):** At $M/R = 0.6$ (for all $d$), $u < 1$ everywhere (`u_max = 0.90` at $d=0$), so linear and all capped steady states agree identically, matching `run 1893`'s `CRY-1232` table.
- **P2 (Where cap pushes excess & $M_{\text{far}}$):**
  - Under **`pass_on`** (flux-conserving cap), excess above $u = 1$ cannot sit at already-full sites and is pushed outward to adjacent non-full sites, expanding the $u = 1$ (and $u \ge 1 - 2/B$) region relative to the linear level set $u_{\text{lin}} \ge 1$ while **strictly preserving Gauss flux** ($M_{\text{far}} = 2M$ to $< 1\%$).
  - Under **`clip`** (non-conserving $u \leftarrow \min(u, 1)$), excess flux above $u = 1$ is destroyed at the core, shrinking the far field so **$M_{\text{far}} < 2M$**.
  - Under **`refuse`/`reflect`** on incoming diffusive hops while sources remain inside, flux cannot enter full sites (`refuse`), blocking transport through the saturated zone unless the source itself also stops when full (which reduces to `clip`!).
- **P3 (Area against $16\pi(2M)^2$ and $2\times 16\pi M^2$):** For $M/R = 0.8, 0.98$ at overlap ($d \le 1.5 R$), a single connected spheroidal/peanut nearly-full region forms at the center; its proper surface area ($16 \times A_{\text{coord}}$ at $u \approx 1$) is smaller than $16\pi (2M)^2$ when the star is only slightly supercritical ($M/R = 0.8$), and approaches/exceeds $2 \times 16\pi M^2$ for $M/R = 1.2$ once the two regions merge (`d <= 2R`).
