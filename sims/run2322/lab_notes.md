# Run 2322: can the swap sign come from the hand? (a look, exact)
The aim: the electron cloud's borrowed swap sign, psi(x2, x1) = -psi(x1, x2) (physics.config law_pauli_antisymmetry),
found from the structure; first candidate, the hand of run 2318 (the Z5 grading of E8 under SU(5) x SU(5)).
## Searched
registry 'exchange sign swap', 'antisymmetry two walkers', 'spin statistics hop', 'half turn exchange' (none);
'pauli exchange' (296): CRY-772 (Lean: the walk does not force the exchange sign; symmetric and antisymmetric states
both exist), CRY-785 (Lean: the exchange sign is minus the swap sign of the second factor, the other hand's spin; equal
values give the singlet), CRY-2043 (computed: carried to two places the rule pins only the spin part, forces the
singlet, and does not contain same-spin electron pairs), CRY-766 (Lean: fermion modes a^2 = 0, {a, a^dagger} = 1 on the
sixteen), CRY-162 (Cl(10) modes), run 2278 (hop8: half-turn exchange R^2 x R^2 gives -1 on every identical pair, the
full step V_L gives +1), run 2319 (one family = five fermion modes, hand (-1)^N).
## Predicted
G1. If statistics were a grading of E8's bracket, some g(a) = <c, a> mod 2 would be even on the 40 handless roots
    (gluons, W, X, ring) and odd on the fermions. Expected: none, since the handless roots span A4 + A4, of index 5 in
    E8, and 5 is odd.
## Result (test_particles.test_statistics_is_not_a_grading_of_the_bracket)
G1 HELD: of the 255 nonzero gradings none is even on all 40 handless roots; none makes the leptons odd. The hand is a
Z5 grading; fermion statistics is not a Z2 grading of E8's bracket in this frame. So the swap sign cannot come from the
hand alone. Left to try: the walker as a spinor (run 2278: -1 on hop8, +1 on the full step), and the fermion modes of
CRY-766 taken across places as a graded product.
