# Run 1721: the exact algebra of run 1714 (the complex tick) in Lean, `Physics/SpaceTime/ComplexTick.lean`

1 Dec 2026. Exact algebra, no dynamics. Nothing in registry/, MAP, map.html, the working rules, PREMISES.md edited; not added to Physics.lean; no git; nothing published.

## Searched first
`registry.py find complex tick` (958 half-hits, BOD-011, BOT-153 and others: nothing on a Lean statement of a complex coin), `find coin` (82: BOD-008 and the Body/Floor coins, not this one), `seen.py complex coin`. Names `sims/run1721/` and `Physics/SpaceTime/ComplexTick.lean` were free (ls). Read: run 1714, 1708 notes, `lib14.py`, `lib8.py`, `CombinedTick.lean`.

## Tested / predicted
`check.py` (floats): predicted by the coordinator that items 1 to 3 go through. Reproduced: J w = (w^T J w) w for a random J in the commutant of S (dim 50), R_a^2 = -1, [R_a, F_b] = 0, [R8, Rev] = 0, [R8, D] 1e-16, [R8, V'_n] and orthogonality 1e-16 for n = x, y, z, (1,2,3) in the repo frame, frame 1 (coin vector 1, n = y) too, S' = Rev for the four lines, Rev S' = 1 - 2P_- (rank 3 for V*, rank 2 for V'_x).

## Results (Lean, `lake build Physics.Storeys.ComplexTick` passes; no sorry, no axiom, no native_decide)
1, 2, 3, 4 proven (statements in the file header). Item 5 (characteristic polynomial, band law) NOT attempted.
Shape found: the abstract coin lemmas (`Cn`, `Sc`, `coin_sq`, `coin_comm`) hold for any R with R^2 = -1, R^T = -R, v.v = 2, v.Rv = 0 on any finite index type; the concrete tick only adds that R8 commutes with Rev and diag(A, B). The orthogonality of V'_n is a one-line consequence of that of M = Rev diag(A, B) (norm n = prod (c_a^2 + s_a^2)) and S'^2 = 1, S'^T = S'.

## Slips
First tries of `linear_combination` in a module failed (ring on vectors); replaced by a congrArg step. A rewrite chain with `one_mul` hit the wrong `1`. No failed predictions.

## Limits
Frame: the repo's coin vector (1,1,1,1)/2 and a unit direction n for every n; the symmetry statement (n = x here, n'' = y in frame 1, 16 symmetries) is run 1714's numerical A5, not proven. Frame equivalence, spectrum, speeds, mass meeting, two-hand pair not in Lean. Rank claims are traces plus Q^2 = 2Q (so rank, since Q/2 is a projector); not an eigenvalue count.
