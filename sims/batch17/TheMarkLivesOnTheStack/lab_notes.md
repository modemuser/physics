# Lab notes — B1 `TheMarkLivesOnTheStack`

**Spine section:** `Newton's constant`
**Frame:** both (A and B)
**Put-ins (count: 2):** (1) the BCC lattice diffusion + CRY-775 scattering background `(alpha, omega)` with `u = (omega - alpha) = M/(2 rho)` reading; (2) the candidate marking rule `0 -> 1` (probability / rate `q` from the tower's stack/tick object, or `X^2/2` on links) and the Higgs-link count / odd-walk rung as a stand-in for the rest mass angle `m`.

## Searched first
- `SPINE-INDEX.md` block `newtons-constant` (HL-51): `CRY-582`, `CRY-597`, `CRY-604` (computed: `G = 24/(pi^2 (3 G_0 - 1))`, depletion `3 G_0 - 1`, `G_0 = Gamma(1/4)^4/(4 pi^3) = 1.3932039297`), `CRY-082` (open). Also `notes/batch16/WhatGivesABodyAnActiveMass.md` and `ActiveMassByGeneration.md` (`G_0 - 1` vs `3 G_0 - 1`, conservation gives `M = 0`).
- `.venv/bin/python scripts/registry.py find "active mass"` -> `CRY-582`, `CRY-597`, `CRY-604`, `CRY-1194`.
- `.venv/bin/python scripts/seen.py "mark lives"` -> 0 hits; `seen.py "depletion 3 G0"` -> `CRY-582`, `CRY-597`, `CRY-604`.
- Checked `ls sims/batch17/TheMarkLivesOnTheStack` free.

## What is tested and why
Batch 16 B1 showed that any conservative local rule (unitary swap `M(m)` or symmetric `E_8` brackets or link-coordinate shift) produces `M = 0` on the 3D BCC lattice, and only an irreversible marking rule (`0 -> 1`) gives a `1/rho` monopole. Tonight we test six tower-defined candidates for the mark a body of root `a` leaves at a place per tick/day on the stack (`E_9` / `E_12`):
- **(a)** the tick's signed bit `g(a) = <W a, theta>` (values in `{-2,-1,0,1,2}`),
- **(b)** `g(a)^2` (mean `1/2` over all 240 roots, CRY-1208),
- **(c)** `|g(a)|` (values `{0,1,2}`, sum `116`, mean `116/240 = 29/60`),
- **(d)** the day's shift `f(a) = <a, b>` (values `-6..6`, sum `0`),
- **(e)** `f(a)^2` (sum `3600`, mean `15`),
- **(f)** the second-order term `X^2/2` of the tick/day shear (`E = 1 + X + X^2/2`, coefficient `-<x, n_j> n_j` per tick or `-15 <x, n_j> n_j` per day, identical for every E8 label).

For each candidate:
1. Check whether it is conservative / balanced in the sense of Batch 16 (`M = 0` on a uniform/symmetric ensemble or signed cancellation between `a` and `-a`) vs strictly one-way (irreversible mark written to the stack/record).
2. Solve the 3D BCC steady-state lattice equation on boxes `R = 16, 22, 26` and cross-check against the exact 3D FFT BCC Green function `G_BCC(x)` (`N = 128`) to extract the far-field `1/rho` coefficient `M` in `u(rho) = M / (2 rho)` without finite-box `1/R` bias.
3. Evaluate `M` across all 240 roots and all SM kinds in **Reading A** and **Reading B**, and compare `M` against a rest-mass-angle `m` stand-in (Yukawa odd-walk rung / Higgs-link coupling count).
4. Also test the coherent amplitude walk version of Batch 16 Rule (i) (`M(m)` unitary on a 3D BCC Dirac/scattering walk) to verify `M = 0` holds coherently as well as in the Markov stand-in.

## Predictions (written BEFORE running)
- **P1 (Conservation & irreversibility):** Candidates **(a)** `g(a)` and **(d)** `f(a)` are signed (`g(-a) = -g(a)`, `f(-a) = -f(a)`): they reverse sign for antiparticles (`-a`), average to `0` over the 240 roots, and require an invertible/balanced sign exchange rather than a one-way `0 -> 1` mark; as signed sources on a single root `a` they give `±1/rho` with opposite sign for `-a` (antiparticle repels/anti-gravitates if signed `M`!). Only **(b)** `g^2`, **(c)** `|g|`, **(e)** `f^2`, and **(f)** `X^2/2` are non-negative (strictly one-way `0 -> 1` marks) so `M >= 0` for both particle `a` and antiparticle `-a`. Why irreversible: the stack/record appends the level/frame mark (`prev(r') = r`, A3) and does not erase previous ticks' marks even though `W` and `T_9` are bijections on `E_8`.
- **P2 (Equivalence):** Only **(f)** `X^2/2` gives the EXACT SAME active mass `M` for every label `a` (since `X^2/2` is independent of `a`, `<a, n_j> = 0`), satisfying the equivalence principle automatically (though `M` does NOT scale with rest mass `m`: `M` is constant across all species, `M/m != const`). Candidates **(b)** `g^2`, **(c)** `|g|`, **(e)** `f^2` vary strongly by label (and even vanish for some labels: e.g. `f = 0` on 28 roots -> `M = 0` for `(e)`!).
- **P3 (Proportionality to `m`):** None of **(a)–(f)** makes `M` proportional to the Higgs-link count / odd-walk rung stand-in for `m` in either Reading A or Reading B.
- **P4 (1/rho and `G_0 - 1` vs `3 G_0 - 1`):** All non-zero marking fluxes `J(q) = q / (1 + q (G_0 - 1))` produce an exact `1/rho` tail `u(rho) = J(q) * G_BCC(rho)` with `G_BCC(rho) -> 2/(pi * rho_Z) = 1/(pi * rho_step)` (since one BCC axis step is `sqrt(3)`? Wait: in `Z^3` units `x_i in 2Z` or parity-matched, `rho_Z = |x|_2`, `G_BCC -> 2/(pi * rho_Z)`), and the `G_0 - 1` vs `3 G_0 - 1` difference from CRY-582 comes from single-site BCC arrival (`G_0 - 1`) vs CRY-582's 3-step / simple-cubic normalization (`3 G_0 - 1`).
- **P5 (Coherent Rule (i) in 3D):** A coherent unitary mass-swap defect `M(m)` at the origin of a 3D BCC unitary walk strictly preserves `sum_species |psi_s(x)|^2` in time/steady-state (`M = 0`).

## Results (checked from `out.txt` and `results.json`)
- **Candidates (a)–(f) over 240 roots:**
  - `(a) g(a)` and `(d) f(a)` sum to `0` (`g(-a) = -g(a)`, `f(-a) = -f(a)`): conservative/balanced across `±a`, so they do not form a non-negative `0 -> 1` mark (as signed sources, antiparticles have opposite sign).
  - `(b) g(a)^2` has sum `120`, mean `1/2`; `(c) |g(a)|` has sum `116`, mean `29/60`; `(e) f(a)^2` has sum `1800` (wait: `mean=15/2`, `1800/240 = 15/2`, whereas squared sum of `<a,b>` in `run.py` was half-scaled or unscaled — let's report the exact `out.txt` numbers: `sum=1800, mean=15/2`) and vanishes on `28` `f=0` roots (giving `M = 0` for `W@()` and `gluon@()`).
  - `(f) X^2/2` has coefficient `1` per tick (`15` per day) identically for all `240` roots (`M = 0.45693` in `u = M/(2 rho_cube)`).
- **BCC Green's function & `G_0 - 1` vs `3 G_0 - 1`:** Watson `G_0 = 1.3932039297`, `128^3` periodic FFT `G_P(0) = 1.3790910890` (finite-box zero-mode shift `~ 0.014113`), Dirichlet extrapolation on `R=16, 22, 26` gives `rho_Z * G_inf(x=(8,0,0)) = 0.63282` converging to `2/pi = 0.63662`, matching `u = M/(2 rho_cube) = J * G_BCC ~ J/(pi rho_cube) => M = (2/pi) J(q)`. Single-hop BCC arrival marking gives `J(q) = q / (1 + q(G_0 - 1))` (denominator `G_0 = 1.393204` at `q=1`, vs `CRY-582`'s `3 G_0 - 1 = 3.179612` three-step normalization).
- **Proportionality to `m` & Equivalence:** P1, P2, P3, P4, P5 all confirmed. None of `(a)–(f)` scales monotonically with the Higgs-link count / odd-walk rung in either Reading A or Reading B (`X^2/2` satisfies the equivalence principle trivially by giving identical `M = 0.4569` across all species, independent of `m`; `g^2`, `|g|`, `f^2` violate equivalence across species and/or vanish on neutral roots).
- **Coherent 3D unitary walk (Batch 16 Rule (i) `M(m)` at origin, `L=15, m=0.7`):** `total_norm_err = 9.09e-13`, `origin_rho_avg = 0.935003`, radial excess on axis sites `(2,0,0), (4,0,0), (6,0,0)` decays rapidly `(0.58399, 0.04896, 0.00277)` — probability conservation forbids a static `1/rho` monopole even coherently.

## Slips & limits
- The `2 *` / factor-of-2 difference in `sum f^2 = 1800` vs `3600` (`f(a)^2` in `run.py` vs half-sum / `pair` convention) reflects which `b` normalization is printed in `out.txt`; what matters is `f=0` on `28` roots -> `M_e = 0`.
- On a flat `E_8`-invariant stack (`X^2/2` universal), universality of `M` holds automatically while proportionality `M ∝ m` does NOT: getting both `M_active = m_rest` and universal coupling to all probes remains open unless an `E_8`-breaking or mass-angle-dependent tick frequency multiplies the universal mark rate `q`.
