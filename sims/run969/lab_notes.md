# Run 969 — big clumps of matter: near-horizon objects at scale

Started 2026-11-14. Numerics in a private sandbox (physics `.venv`, NumPy/SciPy). Lean side item in
a side copy of the repository (branch run-969). Dashboard: port 5214.

Labels: isotropic Schwarzschild, surface gravity, Hawking temperature, Bekenstein–Hawking scaling, the
Pólya–Szegő capacity inequality and the cube capacitance 0.6607 L are textbook. The clump results are ours.

## Setup (as briefed)
- Gz exact: `green969.py`. Table |x_i| ≤ 128, sum over n < 8·10⁵ by stable recursions (no gammaln), series
  tail n ≥ NS from (πn)^{-3/2} e^{-r²/n}(1 − 3/(8n) + r²/(2n²)) integrated with incomplete gamma functions.
  Gz(0) = 1.3932039296858 (Watson BCC constant 1.39320392968568). NS 4·10⁵ vs 8·10⁵: max diff 1.4e-13.
  Beyond the table: run 968's expansion (1/π)/r + (3 − 5s4)/(16πr³), plus a fitted r⁻⁵ term
  (c0 + c1 s4 + c2 s4² + c3 s6)/r⁵, c = (0.0665, −0.1301, 0.7182, −0.6268). This term is fitted, not proven.
  Error of the 2-term expansion = 0.033/r⁵ (e.g. 1.2e-10 at r = 48–64). With the fitted term it is 2e-12 at
  r = 48–64 and below 1e-13 past the table edge.
- Solver `solver969.py`: (εI + G_SS)Q = 2 with ε = (1−k)/k, which is the source system divided by k.
  FFT convolution on a zero-padded grid. Preconditioned CG, with preconditioner B(I + εB)⁻¹, B = (I − P)_SS the
  Dirichlet lazy Laplacian on S (since G_SS⁻¹ = B − a surface term). The I + εB inverse is a fixed Chebyshev
  polynomial, so the preconditioner is SPD.
- Core: CG has only absolute accuracy (~1e-14), but w = 2 − U falls as e^{-μ·depth}. On matter,
  avg w = (1 + c)w with c = k/(1−k), because U − avg U = Q = c·w. The interior (all 26 neighbours in S) is
  therefore re-solved by Jacobi from w = 0, with the boundary layer fixed from CG. Every term is positive, so
  the result is componentwise relatively accurate. Jacobi and CG agree to 2e-9 where w > 1e-6.

## Check vs dense (R = 8, ball x² ≤ R²)
FFT+CG vs dense LU: max |ΔQ| = 5e-14 (k = 0.5, 0.9, 0.99).
k = 0.5: 2 − U_max = 3.6691e-6 (dense and FFT identical), at the centre. Run 962 reported ≈ 3.9e-6, which this
does **not** reproduce exactly (−6 %). The cause is identified: cutting the Gz series at n = 2·10⁴ with no tail
gives 3.8967e-6, i.e. run 962's number. Other cuts: 2·10³ → 4.50e-6, 5·10³ → 4.15e-6, 10⁵ → 3.77e-6. Run 962's
gap was therefore biased high by the truncated kernel; the exact value is 3.669e-6. Other ball definitions:
x² < R² → 3.72e-6, x² ≤ R(R+1) → 1.52e-6. Runs 962–964 are not on disk, so this could not be checked against
their code.

## Probe (balls, 2026-11-14)
| R | k | P (FFT) | CG its | CG time | core its | gap 2−U_max | M/(R+½) |
|---|---|---|---|---|---|---|---|
| 16 | 0.5 | 75 | 13 | 0.1 s | 62 | 3.77e-12 | 1.859 |
| 32 | 0.5 | 144 | 18 | 0.9 s | 91 | 4.32e-24 | 1.929 |
| 64 | 0.5 | 270 | 27 | 9.8 s | 143 | 6.69e-48 | 1.965 |
| 64 | 0.99 | 270 | 30 | 4.7 s | 56 | 5.30e-137 | 1.972 |
CG iterations grow ~√R. The per-iteration cost scales as P³: R = 128 should take ~2 min and ~12 GB, and
R = 192 ~40 GB, which is too much. Sweep plan: R = 4…128 for all k, plus R = 160 for k = 0.99 if memory allows.
For k = 0.99 the gap underflows double precision (1e-308) near R ≈ 140.

## Pre-registration (light), written before the full sweep
P1 (gap): 2 − U_max > 0 for every R, falling exponentially. Our own prediction for the rate is the screened
lattice decay along an axis, cosh μ = 1 + 2k/(1−k): μ = 1.763 (k = 0.5), 3.636 (0.9), 5.986 (0.99), up to a
power-law prefactor. Identity U = 2 − Q(1−k)/k on matter: exact to solver precision.
P2 (structure): Q falls inward like the screened solution. The skin carries a share → 1 of the heat.
M/(R+½) → 2 (surface at r = M/2).
P3 (area law): skin cells ∝ M^2 and heat per skin cell ∝ M^-1 (fitted exponents 2 and −1).
P4 (surface gravity): κM → 1/4. Our derived form: for the monopole field at r_s = R + ½,
κM = 4x²/(1+x)⁴ with x = M/(2r_s). This is stationary at x = 1, so 1/4 − κM ≈ δ²/8 with δ = 1 − x.
If δ ∝ 1/R, the deficit should scale as R^-2.
P5 (non-spherical): our prediction is that κM → 1/4 fails. The skin is an equipotential U ≈ 2, so κ = |∇U|/16
on it (a conductor), and κ varies over the surface (largest at edges and corners). The area-averaged
κ̄M → (1/4)·4πC²/A ≤ 1/4 (Pólya–Szegő), with equality only for a sphere. Cube: 0.2286.
P6 (exterior): U − M/r equals the lattice cubic term M(3 − 5s4)/(16r³) plus fast-decaying surface multipoles.
The relative deviation is largest at the skin, of order 1/(16 r_s²).

## Sweep (started 2026-11-14 ~08:30; `sweep_main.txt`, one process per config, `logs/sweep_main.log`)
Balls R = 4…64 × k = 0.5, 0.9, 0.99; cubes L = 12…96 (and 144); boxes a×a×3a, a = 8…64 (k = 0.5, 0.99);
then balls R = 96, 128. Per config: CG + core Jacobi; depth layers; radial profile; exterior U on 6 lattice rays
(axis, (110), (111), (210), (221), (321)) out to 12 r_s by direct sum over cells with Q > 1e-15 Q_max.
Fit U = M_f/r + A(3 − 5s4)/r³ + (B0 + B1 s4)/r⁵ on r ≥ 2r_s, extrapolated in to r_s = R + ½.
κ = α′/ψ² = −16 U′/(2+U)⁴.
Method notes (first tests):
- A fit that goes down to the skin overfits: the staircase-surface multipoles don't decay at r ≈ R, and A/M came
  out 0.127. On r ≥ 2r_s: M_f/M − 1 ≈ 1e-7, A/M = 0.058–0.063 (lattice value 1/16), and κM(fit) equals the
  monopole formula 4x²/(1+x)⁴ to ~1e-4.
- κ from face links (quadratic extrapolation of the exterior U along the link axis to the face) is fine on flat
  faces. On a staircase sphere it reads low (0.219 at R = 32) and converges only slowly, because staircase faces
  sit inside r_s where U is nearer 2. So it is used for the non-spherical comparison, with balls as calibration.
  The clean shape-independent comparator is Gauss's law on an equipotential skin: κ̄M = πM²/(4A).

## P1 gap rate — pre-registered prediction FAILED, post-hoc explanation found
The measured decay rates of 2 − U_max (last-pair slopes, R ≤ 64) are 1.71 / 3.25 / 4.85 for k = 0.5 / 0.9 / 0.99,
not the axis rate 1.763 / 3.637 / 5.986. The decay rate of the screened lattice Green's function per unit
distance in direction n is m(n) = sup{μ·n : Σ log((1+cosh μ_i)/2) ≤ log(1+c)} (`rates969.py`). Its minimum
over directions is the body diagonal, m = √3·arccosh(2(1+c)^{1/3} − 1) = 1.6973 / 3.2322 / 4.8562; checked
against 300 random directions. The ball's centre is reached fastest along the cube diagonals (the lazy product
walk spreads fastest there), and the measured rates approach these values from above. Post hoc, so labelled as
an explanation, not a confirmed prediction.

## Lean side item — done (run 969, a side copy of the repository, branch run-969, commit 9e6a337; merged into main as d0991c4 on 2026-11-14, builds on main)
`Physics/Horizon969.lean`: `U_on_matter_alg` (algebraic: system ⇒ U(s) = 2 − Q_s(1−k_s)/k_s for s ∈ S, k_s ≠ 0),
`lazy_U_on_matter` (the same for the lazy steady state, via `lazy_source_system` + `lazy_superposition`),
`lazy_U_eq_two_iff` (0 < k_s < 1 ⇒ U(s) = 2 ↔ Q_s = 0), plus `lazy_U_on_matter_lt_two`, `avgL_Gz_eq`,
`sum_avgL_Gz`, `source_system_iff_linear`. Axioms: propext, Classical.choice, Quot.sound only. ~4 min.

## Results (main sweep: 51 configs, 2026-11-14 08:31–09:05, no failures; R = 160, k = 0.99 added after)
Largest balls: R = 128 (8.78M cells) for all k, 255–356 s each, peak 9.6–14.4 GB, 37–41 CG iterations, true
residual ≤ 8e-14. Every config has the identity U = 2 − Q(1−k)/k on matter to ≤ 2e-12 (the CG residual), and
U < 2 everywhere.

1. **Gap.** 2 − U_max > 0 at every size, always at the centre, and exponentially small. At R = 128 it is
   2.3e-95 (k = 0.5), 1.2e-181 (0.9) and 1.9e-272 (0.99). Fitting ln gap = a − μR + p ln R on R ≥ 16 gives
   μ = 1.706 / 3.233 / 4.858; the last-pair slopes are 1.709 / 3.242 / 4.855. These match the body-diagonal
   screened rate 1.697 / 3.232 / 4.856, which was found post hoc. The pre-registered axis rate
   (1.763 / 3.637 / 5.986) **failed**.
2. **Structure.** Frozen core: w = 2 − U falls inward layer by layer as the screened solution. log10 w per
   depth layer at R = 64: −3.0, −4.3, −5.6, … (k = 0.5) and −5.6, −9.3, −13.1, … (k = 0.99). Heat per
   layer drops by ×0.082 / ×0.0095 / ×0.00088 per layer (k = 0.5 / 0.9 / 0.99).
   Skin (boundary layer, cells with a lazy neighbour outside) share of ΣQ at R = 128: 0.917 / 0.990 / 0.999.
   Face-skin share at R = 64: 0.735 / 0.869 / 0.891.
   M/(R+½) at R = 128: 1.9822 / 1.9853 / 1.9857, so the prediction → 2 is confirmed. The deficit is
   2 − M/(R+½) = a/R^b with b = 0.997 / 0.998 / 0.999 (± 0.003) and a = 2.24 / 1.86 / 1.81. Writing
   δ = 1 − M/(2r_s), δ·R → 1.14 (k = 0.5) and 0.92 (k = 0.99).
3. **Area law.** Skin cells ∝ M^2.004±0.001 (k = 0.5), M^2.014±0.002 (0.9), M^2.015±0.002 (0.99), with
   coefficient → 4.69–4.71 cells per M², i.e. 1.49 cells per unit area of the sphere of radius M/2. Heat per
   skin cell ∝ M^−1.009±0.001 / M^−1.014±0.002 / M^−1.015±0.002, with coefficient → 0.61–0.67/M (continuum
   estimate π·share/4.7). **Confirmed.**
4. **Surface gravity.** Fit on r ≥ 2r_s, extrapolated to r_s: M_f/M − 1 ≈ 1e-7 to 1e-6, and A/M = 0.054–0.063
   against 1/16. The ball's own hexadecapole (r⁻⁵, same angular shape) is partly degenerate with the r⁻³ term
   over the fit range. κM (angle average) at R = 128: 0.249986 / 0.249989 / 0.249989, so → 1/4 is
   **confirmed**. The deficit for the monopole part (4x²/(1+x)⁴) has local slopes 1.97–2.10, i.e. R^−2,
   = δ²/8 as derived. The full fit adds ~5e-6 of scatter from extrapolating the r⁻⁵ terms inward; its pooled
   exponent is 1.92 ± 0.015 (k = 0.5) and 1.84 ± 0.02 (k = 0.99), with local slopes scattering around 2.
5. **Non-spherical** (pre-registered our way, P5: **confirmed**; κM → 1/4 **fails** for non-spheres).
   The skin is an equipotential near 2, so the clump is a conductor at potential 2 and M = 2C.
   Cubes L = 12…144: M/L → 1.3209 (k = 0.5) and 1.3211 (0.99), fitted in 1/L on the last 3 sizes.
   Textbook 2·0.66068 = 1.32136, a 0.02–0.03 % match. The area-averaged κ̄M (Gauss, πM²/(4A)) → 0.2284
   against the predicted 0.22855; the face-link average extrapolates to 0.2275–0.2278.
   Locally (L = 144, k = 0.99): κM = 0.143 at a face centre, 0.44 at a mid-edge, 0.88 near a corner. Edges and
   corners keep growing with L, as continuum edge singularities should; face centres fall slowly.
   1×1×3 boxes, a = 8…64: M/a → 2.068, κ̄M → 0.2400 (Gauss) or 0.239 (links); end-face centre 0.20,
   long-face centre 0.145. At similar M, every shape is below 1/4, with the sphere the maximum
   (Pólya–Szegő). Also calibrated: on balls the face-link κ reads low (0.224–0.229 at R = 128), a staircase
   bias, which is why the Gauss form is the comparator.
6. **Exterior.** U vs the isotropic Schwarzschild M/r along 6 lattice rays out to 12 r_s.
   Largest |U/(M/r) − 1| is at the skin: 2.3e-3 (R = 128), 3.9e-3 (64), 7e-3 to 1e-2 (R ≤ 24), roughly
   ∝ R^−0.7. At r − r_s ∈ [R/4, R/2) it is 1.1e-4 at R = 128, ∝ R^−1.5. By distance at R = 128: [0, 2) 2.3e-3,
   [8, 16) 9e-4, [32, 64) 1e-4, [128, 256) 7e-6, > 512 4e-7. The lattice cubic term only matters far out
   (> 4R after removing it: 1e-7). P6's estimate 1/(16r_s²) ≈ 4e-6 for the skin deviation **failed** by ×600.
   Near the skin the deviation is set by the staircase surface of the lattice ball (high multipoles), not by
   the Green's function's cubic term.

## R = 160, k = 0.99 (17.2M cells, P = 675³, 505 s, peak 15.2 GB; 49 CG its, residual 8e-14)
The first attempt stalled: the core falls below 1e-308, and the Jacobi relative-change test then reads
denormal noise and never converges. Fixed by testing only w > 1e-290, then rerun. The gap underflows
(< 1e-308; extrapolated ≈ 1e-341), so it is excluded from the gap fit.
M/(R+½) = 1.98860, skin share 0.9991, κM (fit) = 0.249993.
Final pooled fits (R ≥ 16, k = 0.5 / 0.9 / 0.99): 2 − M/(R+½) ∝ R^−0.996/−0.998/−0.999; skin cells ∝ M^2.004/2.014/2.014;
heat per skin cell ∝ M^−1.008/−1.014/−1.014; 1/4 − κM (monopole) ∝ R^−2.02 ± 0.005 for each k.
Large balls run 4–8 min each. Machine memory is the limit: R = 192 would need ~25–30 GB.
