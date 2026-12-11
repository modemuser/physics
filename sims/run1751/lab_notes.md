# Run 1751: the classical tests of gravity as Lean theorems (GravityTests.lean)

**Searched first.** `registry.py find Shapiro` (17 records hold some word; CRY-085 empty, neighbour
`C_bound`), `find light bending`, `find Newton inverse square` (CRY-083, CRY-086); audit
`notes/map-audit-2026-12-01-night.md` section 5 item 2; runs 1667, 1672, 1675 (computed: light
bends by twice Newton, bodies fall as Newton, perihelion Einstein's).

**Tested** (`check.py`, sympy): d/dρ N(M/ρ) = 4M/(2ρ+M)^2; d/dρ ln N = 4M/(4ρ²-M²), minus M/ρ² =
M³/(ρ²(4ρ²-M²)); 1/r harmonic in 3D; redshift remainder (a-c)(2(a-c)-ac)/((a+2)(2-c));
n-(1+2U) = U²(U+14)/(4(2-U)); ∫ b/(x²+b²)^{3/2} = 2/b (sympy and trapezoid: 0.0039999995 vs 0.004);
log(x+√(x²+b²))' = 1/√; N² = 1-2U+2U²-..., ψ⁴ = 1+2U+3U²/2+...; C = 1-2U+9U²/4.

**Predicted** (coordinator): items 1, 2, 5 easy; 3, 4 at least as antiderivative statements.

**Results.** All five landed fully in Lean, including the improper integral over ℝ (via
`integral_of_hasDerivAt_of_tendsto`, integrability by nonnegative derivative on each half-line and
evenness) and the Shapiro interval integral in closed form. `lake build Physics.Storeys.GravityTests`
passes; no sorry, axiom or native_decide.

**Slips.** Mathlib's `IntegrableOn.comp_neg_Iic` timed out (whnf); used `comp_neg_Iio` on a rewritten
`Ioi (-0)`. `convert` left function goals; `HasDerivAt.congr_deriv` was the fix. A first PPN bound
for ψ⁴ is stated with 3U² (true constant 3/2 + U/2 + U²/16 ≤ 2.07).

**Limits.** Slow-body acceleration = -∇ ln N and light = ray of index 1/C are the meanings of clock
and light speed, not derived; deflection and delay are first order in M along the straight path;
no perihelion integral; the harmonic profile U = M/ρ is from the runs.
