# Run U1: TheEntropyThatFollows

**Spine section:** `Two counts called entropy`
**Assumes from Part T:** T3 + T4(c) (`T = kappa/(2 pi) = 1/(8 pi M)` from imaginary-time period `8 pi M`).
**Searched first:** `registry.py find "Legendre"`, `CRY-1233`, `CRY-582`, `Batch18/WhichCountIsTheEntropy.md`, `Batch18/TheRulerAcrossAShell.md`.

## What is tested (predictions before running)
- P1: Integrating `dS = 8 pi M dM` gives `S = 4 pi M^2 = A/4`. Working backwards across batch 18 B3's five counts:
  - places & empty ticks (`k = 1`): `M^2` matches `4 pi M^2` at fixed `a = 2 sqrt(c)`: longitudinal BCC (`c = sqrt(3)/4, sqrt(3)/8, sqrt(3)/2`) gives `a = 1.3161, 0.9306, 1.8612 l_P` (all fail `CRY-582`'s `a >= 2.287 l_P`); transverse-dilated (`psi^4` on area: `c -> 4c` or `16c`) gives `a = 2.6321, 5.2643 l_P` (both pass `2.287`).
  - bits present (`M^2 B`): requires `B = a^2/sqrt(3) = const`, contradicting a 1-place shell (`B ~ M/a`).
  - arrangements (`M^2 ln B`): requires `B = exp(a^2/sqrt(3)) = const`, contradicting `B ~ M/a`.
  - marks fed (`M`): requires `mu ~ 1/M`.
- P2: If `a >= 2.287 l_P` is imposed with longitudinal BCC places, the shell must have thickness `n_places = a^2 / sqrt(3) >= 3.019` places (`B <= 1.159 M/l_P`).

## Limits
Inverts batch 18 B3's shell formulas (`[smooth profile]` + `[whole counts]`); inherits T3+T4(c)'s vacuum assumption for `T = 1/(8 pi M)`.
