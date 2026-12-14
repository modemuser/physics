# Run 2443: one tick, three forms

Searched first: CRY-NEW-235, CRY-NEW-236 (run 2442), CRY-1503 (the T_j mixed: E8 content machine side, link terms
above), the four links each with its own stack.

Asked: are the machine's W, the modem's tick [[W, 0], [g n_j, I]] and the full T_j one tick read with three forms?
Predicted: the restricted tick keeps a form in which the links are null and do not pair with each other.

Results (exact, tests in tests/modem/test_e12_tick.py): W keeps E8's form. The restricted tick keeps
G_MODEM = diag(E8, 0_4) and not G12. The full T_j keeps G12 = diag(E8, 1 - J) and not G_MODEM. The two forms differ only
by the links' mutual pairing <n_i, n_k> = -1. In E9 alone (E8 + delta, G9 delta = 0) the Coxeter element in the basis
(E8, delta) has upper right 0 and lower right 1. Prediction held.

Reading: the 0 and the 1 are E9's, forced because delta is null and orthogonal to everything; the modem is four E9
stacks side by side; turning on the links' pairing with each other is the step to E12 and gives theta, the shear and the
stretch. Not shown: that the observer can build the full T_j from what the modem passes (it needs the root); not in Lean.

Added (same run): the observer never sees a tick whole. W^30 = 1; with E12s form the balanced order has the Salem factor
x^6 - 6x^5 - x^4 - 4x^3 - x^2 - 6x + 1, phases 0.3679564 and 0.1737793 of a turn that never return. CRY-NEW-238.
