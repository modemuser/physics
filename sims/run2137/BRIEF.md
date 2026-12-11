# run2137 brief: Pauli's principle as E8's alternating sign (7 Dec, discussion)

Not started.

## Searched first
CRY-238 (our Pauli hunch: 2a not in E8, Cl(10) c†² = 0), CRY-162 (Cl(10) mode exclusion, target spec),
MAT-007, QUA-102 (old map: why only unlike things meet), run 2136 (exact by hand: under X2 a meeting leaves
the pair equal (⟨a,b⟩ = −1: a' = b' = a + b) or opposite (+1: b' = −a'), product ±2, barred from meeting).
Textbook: det s_α = −1, ε(w) = (−1)^{ℓ(w)}; Weyl's alternating sum A_λ = Σ_w ε(w) e^{wλ} vanishes iff λ is
fixed by a reflection (on a wall); for type A, Weyl denominator = Vandermonde = Slater determinant of free
fermions (characters as fermion wavefunctions).

## Tested
1. Exact, small: chronons evolved through meetings (X2), each meeting weighted by det = −1. Is the total sign
   of an exchange of two chronons (a, b) -> (b, a) through meetings always −1 (odd number of reflections)?
   Enumerate all routes of up to L meetings for small sets; report any route of even length.
2. Wall: do states fixed by a reflection (the barred pairs of run 2136) cancel in the signed sum over routes?
3. The real test: many chronons evolving by meetings, amplitudes summed with signs: does the signed sum come
   out as the alternating sum (antisymmetric under exchange) BY ITSELF, or only if antisymmetrisation is put in?
   Say plainly which.
4. Lean (later batch) for the exact parts.

## Predictions
1: every exchange route has odd length (sign −1): not certain; parity of routes in a Coxeter group is fixed by
   the element, so it holds iff the exchange is one element of odd length — check.
2: yes, walls cancel (textbook).
3: not predicted with confidence; this is where the hunch stands or falls.

## How
Small first, exact integers; time it; dashboard.html + progress.json; one round; lab notes: searched, tested,
predicted (verbatim), results, slips, limits; label textbook / our reading / new to us.
