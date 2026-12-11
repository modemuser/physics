# Run 1706: the exact identities of run 1705's E38 pocket and Toda masses, in Lean

Files: sims/run1706/check.py (sympy exact integers, numpy only for eigenvalues); Lean `Physics/Masses/IslandFromTodaMasses.lean` (not added to Physics.lean, no registry edit, no premises write). Folder and Lean name were free (ls). Run 1705's folder is untouched.

## Searched first
`registry.py find toda` (16 records hold "toda": BOT-115 first, then the Toda mass records CRY-563/568/642 as run 1705 found), `find island`, `seen.py toda`. Nothing in the registry states p(y) = y^4 - 30y^3 + 240y^2 - 720y + 720 or 1711 = p(-1) as a theorem; run 1705 item 3 has it by sympy only.

## Tested
M = sum_{k<30} (c^k theta)(c^k theta)^T C, in root coordinates, c the bipartite Coxeter element (F = mirrors of nodes 2,3,5,7; G = 1,4,6,8; c = G F), theta = (2,3,4,6,5,4,3,2). Checked: c^30 = 1, c^15 = -1, charpoly(M) = p(y)^2 exactly, p(M) = 0, trace M = 60, det(1+M) = 2927521 = 1711^2, (1+M)(-q(M)) = 1711 with p(y) = (y+1) q(y) + 1711, q = y^3 - 31y^2 + 271y - 991. Power sums of p's roots 30, 420, 7560, 144720 (traces of M^k are twice these). Numerics: eigenvalues of M are the four roots of p, each twice; 60 PF_a^2 for a = 1, 2, 4, 7 are those roots (8 Toda values: 60 PF^2 of nodes 8,6,3,5 are the other Galois orbit, not roots of p).

## Predicted
Coordinator: 1711 = p(-1) exactly. Mine: the matrix M of the run is integer and symmetric, with spectrum p^2 (each plane is two-dimensional); the inverse of 1+M is -q(M)/1711 with denominator exactly p(-1).

## Results (all in Lean, build passes, no sorry, no axiom, no native_decide; decide +kernel on integer matrices as in FamilyHelix)
- c^30 = 1, c^15 = -1; M explicit integer matrix; tr M = 60; p(M) = 0; tr M^2, M^3, M^4 = 2*(420, 7560, 144720).
- Q = -q(M) explicit; (1+M) Q = Q (1+M) = 1711 (derived algebraically from p(M) = 0 via aeval of a polynomial identity).
- Over any field: p = prod (X - y_j) gives e1 = 30, e2 = 240, e3 = 720, e4 = 720 (Vieta, by coefficient comparison), power sums, prod (1 + y_j) = 1711.
- So the pocket's form 1 + M has inverse with denominator 1711 and, if the y_j are M's eigenvalues, det = 1711^2.

## Slips
First Lean drafts: name clash between FamilyHelix.C (Cartan) and Polynomial.C; sign slips in linear_combination; noncomm_ring does not handle numeral scalars (fixed by pushing a polynomial identity through aeval). No slip in the maths.

## Limits (not proved)
charpoly(M) = p^2 and det(1+M) = 1711^2 (only p(M) = 0, the traces, and Vieta; the two together fix the spectrum but this is not packaged as a theorem). That y_j = 60 PF_a^2 (Toda masses squared of orbits 4, 2, 1, 7): the Kostant/trigonometric statement is numerics in run 1705. That the orbit is the hub's, that S_38 = sum Pi_j/(1+y_j) on the Coxeter planes, the pocket as a projection of the 38-dimensional lattice, the gap 72/1711. Reading: "1711 = prod(1 + m_j^2)" with m_j^2 = y_j is right as an identity of numbers (the y_j ARE the m_j^2 of run 1705, up to the numerical identification with PF); proved here only for y_j the roots of p.
