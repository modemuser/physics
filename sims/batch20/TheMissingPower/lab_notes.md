# Lab Notes — J1 `TheMissingPower`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find shear quadrupole "1/5" "-4" EIN-086` -> 4 records (`CRY-074`, `CRY-1303` / Batch 19 `WavesFromTwoBodies`, `EIN-086`, etc.; `CRY-1303` explicitly flags: *"Not shown: convergence. Five frequencies on one box (L=40), one sponge, one source width and one detector radius; the rank-two ratios scatter between 0.35 and 1.07"*).
2. `.venv/bin/python scripts/registry.py find "X^2" EIN-077 EIN-086 "1/5"` -> 9 records (`CRY-1303`, `EIN-086`, `CRY-1221` Batch 17 B1 where `X^2/2` is the isotropic tower marking rule giving `M = (2/pi)/G0 = 0.456947`).
3. `.venv/bin/python scripts/seen.py shear quadrupole radiation 1/5 "-4"` -> 4 lines (`MAP.md` `HL-53`, `CRY-1303`).

## Goal
1. Resolve why Batch 19 `WavesFromTwoBodies` (`L=40`, `r_det=8.5`, `R_sponge=12`, `sigma=0.55`, `4.5` orbits) had `P_r2 / P_GR` scatter between `0.345` and `1.069` (`mean = 0.7715`, slope `6.312` vs `6.000`).
2. Sweep box size `L`, detector radius `r_det`, sponge start/thickness, run duration (`n_orb`), source width `sigma_src`, and step `dt` independently to isolate each artifact, and compare against the exact continuum retarded quadrupole near-zone correction.
3. Determine explicitly whether `X^2/2` (`CRY-1221`) or anything in the lattice counts derives `w = -4` (`EIN-077`) or `1/5` (`EIN-086`).

## Predictions (written BEFORE running `run.py`)
- **P1 (Why Batch 19 scattered):** At `omega_orb = 0.10..0.24`, gravitational-wave frequency is `omega_GW = 2 * omega_orb = 0.20..0.48`, so `lambda_GW = 31.4..13.1`. In `L=40` (`R_bound = 18.5`), the `6.5`-unit sponge is `< 0.5 lambda_GW` at low `omega`, reflecting standing waves back across `r_det = 8.5` (`k_GW r_det = 1.7..4.1`), while `4.5` orbits has not cleared turn-on ringing. Increasing box size (`L = 40 -> 56`), moving `r_det` out (`8.5 -> 15.0`, `k_GW r_det = 3.0..7.2`), widening the sponge (`10+` units), and evolving `7+` orbits will collapse the scatter from `+-40%` (`0.345..1.069`) to `< +-8%` and bring `mean P_r2 / P_GR` toward `~ 0.90..1.00` and slope toward `6.00 +- 0.15`.
- **P2 (Source width & `dt`):** Changing `sigma_src` (`0.55 -> 0.85`) tests whether `1` BCC-unit discretization caused a systematic normalization deficit or cutoff at high `omega` (`k_GW sigma`); `sigma = 0.85` suppresses high-`omega` grid jitter while adding only mild `O(k_GW^2 sigma^2)` Gaussian attenuation (`~3-8%`). Halving `dt` (`0.20 -> 0.10`) will change `P_r2/P_GR` by `< 1%`, ruling out leapfrog time-step dispersion as the `23%` deficit.
- **P3 (Does `X^2/2` or counts derive `-4` or `1/5`?):** **NO.** Examining `TopDown/Einstein/QuadrupoleRadiation.lean` (`EIN-086`) and `CRY-1221`, `X^2/2` is an E8 tower mark operator that gives a label-blind isotropic mark rate `(2/pi)/G0`; neither `X^2/2` nor scalar BCC counts contain the linearized-GR energy weights `+1` (field), `-4` (flow, `EIN-077` from `alpha_1 = 0`), and `2(W:W) - 2(tr W)^2` (tensor) that sum `1/30 - 1/3 + 1/2 = 1/5`.

---

## Extended J1: One `chi` (`4` numbers) vs Pair of `chi` (`10` numbers) at a place (6 Dec)

### Pre-run Predictions (written BEFORE running `chi_pair_test.py`)
- **P4 (4-link Gram `1 - J` = Minkowski `eta` basis change):** A symmetric `4 x 4` link-pair count table `h_{jk}` (`10` components) transforms linearly under the 4 null-link matrix `V` into the cartesian symmetric tensor `Psi_{mu nu}` (`eta = diag(1, -1, -1, -1)`), matching `Tr(G^{-1} h G^{-1} h)` and `Tr(eta Psi eta Psi)` identically (`residual = 0` in SymPy).
- **P5 ("One `chi` at a place", `X = A_0 I + A · sigma`, `4` real numbers):**
  - `(a)` Static `c = 0`: reduces identically to `u = M / (2 rho)` with the same clock/ruler.
  - `(b)` Dynamic binary with NO put-in weights: Maxwell transverse flux `|dA_perp|^2` gives `+(1/20) A:A = (1/4) P_GR` (spin-1 vector modes, zero TT `(h_+, h_x)`); raw `det(dX)` gives `-(1/20) A:A` (negative); with `-4` put in (`1/30 - 1/3`), `-3/10 A:A` (`-3/2 P_GR`). Fails `(b)`.
- **P6 ("A pair of `chi` at a place", `10` symmetric components `Psi_{mu nu}`):**
  - `(a)` Static source `T^{00} = rho` excites only `Psi_{00} = M / (4 rho)`; trace-reversal gives equal clock and ruler (`gamma = 1`, `u = M/(2 rho)`).
  - `(b)` On the `10`-entry symmetric Minkowski table `Psi_{mu nu}`, raw Frobenius `2 Tr(eta dPsi eta dPsi) = 2 dPsi_{00}^2 - 4 |dPsi_{0i}|^2 + 2 dPsi_{ij}^2` **derives `-4` automatically** from `(0,i)+(i,0)` off-diagonal signature `(+1)(-1)`, giving `(7/30) A:A = (7/6) P_GR` on circular orbit; subtracting the single trace term `-(Tr(eta dPsi))^2` gives **exactly `(1/5)(A:A - T^2/3) = (32/5) mu^2 d^4 omega^6`** (`1/5` AND `-4` derived from one Minkowski quadratic form on the pair of `chi`, with `T = 0` circular flux `(h_+, h_x)`).
- **P7 (3D BCC 6-component verification at `L = 40`, Sommerfeld BC):** Evolving all 6 nonzero components `(Psi_{00}, Psi_{0x}, Psi_{0y}, Psi_{xx}, Psi_{xy}, Psi_{yy})` of `Box Psi_{mu nu} = -4 pi T_{mu nu}` simultaneously will confirm directly from the lattice fields: `P_00 / P_GR ~ 1/6`, `P_chi_perp / P_GR ~ 1/4`, `P_raw_frob / P_GR ~ 7/6`, and `P_pair_trace_rev / P_GR ~ 0.94..1.00`.
