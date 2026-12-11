# Run 1796: a body in an ambient count (3 Dec)

**Searched first.** `registry.py find` "ambient background potential two bodies clock source" and "own mass quarter half test
body": 0 records by those words; by id: CRY-793 (two bodies with the superposed excess are not a vacuum solution), CRY-896 and
CRY-916 (own mass 1/4 against 1/2), CRY-904 (a constant count alone is flat space rescaled). `seen.py` "u_bg": run 1586 only
(unrelated); "Brill": H-098 and its records. the reviewer's night-6 note `notes/batch6/TheEvenBlur.md` has the case b = a.

**Tested, and why.** the reviewer found that an even count u_bg added to a body's M/(2ρ) shifts the local tests of gravity:
γ = 1 − u_bg. It read this as a bound on the other worlds' even background. The same algebra applies to our own matter
around a body, so the question is which rule the shift comes from. Metric diag(−N², ψ⁴δ), ruler ψ = 1 + U + a/(2ρ), clock
times ruler Nψ = 1 − U − b/(2ρ), U constant; a and b the body's amounts in the two counts.

**Predicted (by hand, before the script).** Writing ψ = (1+U)(1 + a'/(2ρ)), Nψ = (1−U)(1 − b'/(2ρ)) and passing to the far
observer's units r = (1+U)²ρ: A = a(1+U), B = b(1+U)²/(1−U), mass (A+B)/2, γ = 2A/(A+B). So (1) b = a gives γ = 1 − U;
(2) B = A, that is b = a(1−U)/(1+U), gives exactly the isotropic Schwarzschild form: zero stress, γ = β = 1; (3) no other b
gives γ = 1.

**Results (sympy, exact).** All three held. G⁰₀ = 0 and
Gʳᵣ = −2 Gᶿ_θ = −64ρ³(Ua + Ub − a + b)/((2Uρ + a + 2ρ)⁵(2Uρ + b − 2ρ));
γ = 2a(1−U)/(a(1−U) + b(1+U)), β = (3a(1−U) + b(1+U))/(2(a(1−U) + b(1+U)));
b = a: γ = 1 − U, β = 1 − U/2 (the reviewer's result confirmed); b = a(1−U)/(1+U): all components vanish, γ = β = 1, and it is the
only solution of γ = 1.

**Reading.** (1−U)/(1+U) is the clock rate N of the ambient count. So Einstein's vacuum around a body in an ambient count
asks: the body's amount in the clock's count = its amount in the ruler's count × the local clock rate. The paper's rule
(one count u, sources add, clock and ruler read the same sum) has b = a and predicts γ − 1 = −U from ordinary matter around
us: about −1e-6 from our galaxy alone (U half the depth of the potential; from memory), against a measured
(2.1 ± 2.3)e-5 (from memory).

**Slips.** None in the run.

**Limits.** U constant (no tide), one body. Not computed: two finite bodies under the local-rate rule and whether that gives
the interaction coefficient 1/2 of CRY-916; whether the marking net can be made to mark at the local rate. The sizes of U
are from memory. Computed, not Lean. Record: CRY-933.
