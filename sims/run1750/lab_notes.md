# Run 1750: two closers in Lean: Koide from three events of two; three families on one clock

1 Dec 2026. Folder checked free (ls); Lean names checked free (ls). Nothing in registry/, MAP.md, map.html, the working rules, PREMISES.md touched; no git; no full lake build; nothing published; not added to Physics.lean.

## Searched first
Read FamilyTriangle.lean (whole), runs 1745, 1744, 1742, 1739 notes, TwoRulesGiveSchwarzschild.lean (N = alpha/omega), RealMeeting.lean (header, rotation form). registry.py find / seen.py were NOT run by this worker (brief gave the sources); the coordinator holds the searches.

## Predictions (coordinator): both files land, every theorem proven.
## Numerics first (check_koide.py, check_clock.py)
* 200 random (theta, delta): events involutions, M = 1 + sin(theta)(uP + conj u P^-1), M v_j = sigma_j v_j with v_j = (1, w^{2j}, w^{4j}), Q = (1+2 sin^2 theta)/3: max defect 3e-15. At A = sqrt2: sums 3 and 6; sigma_1 = 0 exactly at delta = pi/12, negative beyond (delta = 0.3: -0.037); at 2/9: 2.379, 0.0403, 0.580.
* rotation addition, dealt words (random words, 4x4, U0 = diag(1,1,-1,-1) commuting with K): defect 1e-15. Rest ratios and Koide 2/3 unchanged at U = 0, 0.1, 0.5, 1; d ln omega_j/dU = -1 at 0 for all three (finite difference).
## Lean results (both files build, no sorry/axiom/native_decide; axioms only propext, Classical.choice, Quot.sound)
* KoideFromEvents: general (a, b, u) sum identity, involution, Hermitian, eigenvectors, trig sums, Q formula, iff, positivity window |delta| <= pi/12 (sharp), Koide for m = sigma^2, collecting theorem.
* ThreeFamiliesOneClock: rot_add, rot_pow, word_eq (any dealing order), rest_phase, ratio independence, rest_ratio, log derivative -1/(4 alpha omega) (= -1 at 0), Koide at every potential, collecting theorem.
## Slips
* First sketches: simp turned the real cast sin theta into complex sin, breaking eigval_eq; fixed by stating it for a generic real b. A first hasDerivAt via id gave function-equality goals; fixed with congr_deriv. No failed mathematical prediction.
* The positivity window came out as exactly pi/12 (15 degrees), not a looser bound: delta = 2/9 < pi/12 = 0.2618, margin 0.040 rad.
## Limits
Premises are hypotheses: three events of two in a fixed cyclic order are the definitions, mass = square of eigenvalue, hop share 1/2 (iff for Q = 2/3, not derived), meeting only at advancing events, exact dealing, dealing frequency = N, flux counted against body's own events. Not shown: moving bodies, random dealing, the 3x3 family algebra acting on a walk (sectors are three commuting copies), tower's own U(0) (any U0 commuting with K). Koide with negative sigma holds for signed roots only (koide_signed).
