# Lab notes — B3 `SecondOrderMassesInFull`

**Date:** 2026-12-04  
**Question:** Re-examine Batch 14 B9's `O(λ^2)` modes in full: (a) exact state content (kind, places, hands, eigenvector weights by place); (b) exact second-order formula `m_light = λ^2 K / gap` and proof of the golden ratio from the 5-cycle; (c) whether `λ` alone gives mass when `m = 0`; (d) third-order (`O(λ^3)`) scan over `{3,4}`, `{3,4}` + one link into `{0,1,2}`, and the path `0-1-2-3-4`; (e) `q ≠ 0` dispersion / mass shells and speeds of the light modes.

**Searches run first:**
1. `scripts/registry.py find second order golden` -> `CRY-485` (FCC12), `CRY-855` (600-cell golden-ratio fold). No `O(λ^2)` mass-hierarchy match from Batch 14 registered yet beyond `GenerationsOnTheWalk`.
2. `scripts/seen.py second order lambda` -> `CRY-647..661`, `CRY-839..846`, `CRY-1154` (WhatBreaksTheClockOfFive), `CRY-1162` (`Q(√5)` ring power modes).

**Pre-registered predictions (before running):**
1. **(a) State content:** In the `5 + 10` lepton model on `{3,4}` and the full `25`-root `e^c + L` (`400 × 400`) walk, the light `O(λ^2)` modes have dominant weight on the Fourier combinations orthogonal to the `O(λ)`-coupled heavy states, with `O(λ)` mixing amplitude onto `{3,4}`-coupled heavy modes; both hands `(L, R)` participate symmetrically through `X_16`.
2. **(b) Formula & golden ratio:** Second-order perturbation of `U_5 = (P ⊗ I) exp(-i λ H_yuk)` shifts degenerate `O(λ)` null modes via non-zero frequency gaps `Δω = 2π k/5` (`k = 1, 2 mod 5`), giving rational/algebraic coefficients in `ℚ(√5)` whose two nonzero lepton eigenvalues stand in the golden ratio `φ` (or `φ^2`) from `2 cos(2π/5) = (√5 - 1)/2` and `2 cos(4π/5) = -(√5 + 1)/2`.
3. **(c) `m = 0` test:** With `m = 0`, both `O(λ)` and `O(λ^2)` shifts STILL remain nonzero, because the unperturbed splittings come from the 5-place shift `2π k/5` rather than `m` (`λ` alone creates rest frequencies in `U_tick`!).
4. **(d) Third-order scan:** `{3,4}` alone has only `O(λ)`, `O(λ^2)`, or `0` (exact massless) modes; adding one link into `{0,1,2}` or using the path `0-1-2-3-4` can break a symmetry and lift a mode first at `O(λ^3)`? We will test directly across up, down, and lepton blocks.
5. **(e) `q ≠ 0` mass shells:** Away from `q = 0`, all `O(λ^2)` light modes stay on smooth `ω(q) ≈ ω_0 + c_eff^2 q^2 / (2 ω_0)` mass shells (no gap-closing), with reduced effective speed compared to `m`-only free propagation due to mixing across `k ≠ k'`.
