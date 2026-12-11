# B1: What gives a body an active mass? (`sims/batch16/WhatGivesABodyAnActiveMass/`)

## Searched first
- `.venv/bin/python scripts/registry.py find "active mass" "depletion"` -> `CRY-582` (Newton's constant in steps, `G = 24/(pi^2 (3 G_0 - 1))`, depletion factor `3 G_0 - 1` where `G_0 = Gamma(1/4)^4/(4 pi^3) = 1.3932039297`).
- `.venv/bin/python scripts/seen.py "absorbing vertex" "3 G_0"` -> 0 matches in seen.
- Read in full: `spine/newtons-constant.md`, `spine/bridges-to-gravity.md`, `CRY-582`, `CRY-597`, `CRY-604`, and `sims/batch15/SharesAtAPlace/run.py` / `notes/batch15/SharesAtAPlace.md` (`CRY-1194`).
- Read `CRY-1106` (ring shares `(alpha_ring, omega_ring)` of the 23 W-rings, 126 empty to 114 carrying overall).

## What is tested and why
On the E12 walk as it stands, Batch 15 B10 (`CRY-1194`) showed that a resting walker produces `Delta u(x) = 0` everywhere outside its support (no `1/rho` excess tail, so active mass `M = 0`). Meanwhile `spine/newtons-constant.md` defines active mass `M` as the number of walkers a body takes in per step, appearing in the far-field excess `u(x) = M/(2 rho)`. Here we test three candidate rules (each explicitly named as a put-in), in **both Reading A (tick's frame) and Reading B (old labels)**:
1. **Rule (i) — The mass swap / E8 bracket (`a + b = c`):**
   - (i-a) Unitary swap `M(m) = cos m - i sin m X_16` on a single root label or on arriving walkers: does a unitary hand-swap at the origin generate a steady `1/rho` excess `u` in a 3D BCC background of walkers?
   - (i-b) E8 bracket `a + b = c in Phi(E8)`: for every body root `a` of each kind (Reading A and Reading B), enumerate exactly which arriving root labels `b` satisfy `a + b in Phi(E8)` (absorption/combination channel) or `a - b in Phi(E8)` (re-emission), and check whether a symmetric unitary bracket coupling produces a net sink/source or zero net excess unless an irreversible marking/absorption condition is added.
2. **Rule (ii) — "A horizon marks every arriving tick" (`the working rules`):**
   - A body at the origin of the 3D body-centred cubic (BCC) lattice (`8` steps `(+-1, +-1, +-1)`) converts arriving empty ticks (`0`) into bit-carrying ticks (`1`), or symmetrically shifts local shares `Delta omega_0 = q * alpha_arr` (probabilistic conversion `q` per arriving walker of type `0`, or fixed rate, with exact BCC lattice Green's function `G(n)`).
   - Compute exact steady-state excess `u(x)` on a 3D BCC lattice (exact Green's function via Fourier integral / `G_0 = Gamma(1/4)^4/(4 pi^3)` + finite-lattice exact linear solve on `L x L x L` BCC grid to check convergence to `1/(pi rho)`), verify the depletion factor `1/(1 + q (3 G_0 - 1))` / `3 G_0 - 1` (`CRY-582`, `CRY-597`), and extract the active mass `M` from `u(x) ~ M/(2 rho)`.
   - Test five physical candidates for the body's conversion probability/strength `q` (each a named put-in):
     - (ii-A) `q = q(m)` proportional to rest mass angle `m` (or `sin^2 m` / `2 m / pi` as in `CRY-582`);
     - (ii-B) `q = omega_ring` (the share of ticks at which the body's label carries a nonzero bit `g != 0`, `CRY-1106`);
     - (ii-C) `q = |Q|` or `Q^2` (electric charge squared);
     - (ii-D) `q` proportional to the E8 bracket channel count `n_bracket(a)` from Rule (i);
     - (ii-E) `q = 1` (a maximal/universal horizon marking every arriving empty tick, `M` independent of kind/rest mass angle `m`).
3. **Rule (iii) — The tick's bit `g != 0` shifting the link coordinate:**
   - A body at the origin whose label has bit `g != 0` shifts the link/lattice coordinate of passing walkers by `g` (or modifies the local Peierls/hop phase by `g` at the origin) on the 3D BCC lattice. Solve the steady-state 3D BCC walk / density balance to see whether a background of walkers sees a localized shift `g != 0` as a monopole sink/source (`1/rho`, `M != 0`), a dipole (`1/rho^2`, `M = 0`), or zero far-field excess (`M = 0`).

## Predictions (written BEFORE running)
- **P1 (Rule i):** A unitary mass swap `M(m)` at the origin conserves total walker density (`sum_x |psi(x)|^2`) and preserves particle-number current; therefore a unitary swap alone gives zero steady-state excess `u(x) = 0` (`M = 0`). On the E8 roots, every root `a` has exact bracket degree `56` in `Phi(E8)` (`|{b : a + b in Phi}| = 56`, identical for every root of E8 by Weyl transitivity!), so total E8 bracket channel count does NOT distinguish particle kinds or rest mass angles `m` (though restricted to specific target/mediator subsets, counts vary by kind).
- **P2 (Rule ii):** Converting arriving `0`-walkers into `1`-walkers at the origin at rate/probability `q > 0` DOES produce an exact `1/rho` far-field excess `u(x) -> M/(2 rho)` with `M > 0`, matching the exact BCC Green's function `G(n) ~ 1/(pi rho)` and the depletion factor `3 G_0 - 1 = 3.17961...` (`M = (24 / pi^2) * ...` in lattice units). However, `M` is strictly proportional to the put-in conversion probability `q` (modulo the depletion denominator `1 + q(3 G_0 - 2)` or `1 + q(3 G_0 - 1)`):
  - if `q = (2 m / pi)/(3 G_0 - 1)` is put in, `M prop m` (action = reaction);
  - if `q = omega_ring` (from `CRY-1106`), `M` depends ONLY on the ring's bit share (`1` for W, `1/3` for gluons, `8/15` for Q, `7/15` for d^c, `2/5` for u^c/singlets, `1/5` for e^c, `1/2` for X/L — so neutral/gauge states like `W` and gluons would have LARGER active mass `M` than `e^c`, and `M` is NOT proportional to rest mass angle `m` or `Q^2`);
  - if `q` is constant (`q = 1`), `M` is identical for all bodies (`M` independent of `m`).
- **P3 (Rule iii):** Shifting a link coordinate or hop phase locally at the origin by `g != 0` preserves total walker number (a local link-shift or gauge defect / hopping asymmetry) and generates at most a local perturbation or dipole (`O(1/rho^2)`) in steady state, NEVER a `1/rho` monopole excess (`M = 0`).
- **P4 (Overall):** Only an irreversible species-conversion / absorbing-and-re-emitting marking rule (Rule ii) generates `M != 0`; the tower's own unitary swap (Rule i) and link-coordinate shift (Rule iii) give `M = 0`. None of the tower's own intrinsic label numbers (`omega_ring`, `|Q|^2`, bracket count) reproduces proportionality `M prop m` with the rest mass angle `m`.
