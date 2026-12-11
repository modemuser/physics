# Run 1190: the textbook's all-orders variable for our metric (scoping large box 1)

23 Nov 2026. Attempt the largest things, at least to see how large they are.

## By hand, before the run
Landau and Lifshitz write Einstein's equations exactly as one linear rule fed by matter plus the
field's own stress, for the variable G^mu nu = root(-g) g^mu nu. For clock N and ruler L at
rest: G^ij = N L delta_ij, G^00 = -L^3/N. For two tables N L = 1 - u+ u-.

## Predictions
 G1  With the second-order repair h_ij = 2 u v delta - 8 chi_ij (trace of chi = u v):
     G^ij = delta_ij - 4 Psi_ij, Psi_ij = u v delta_ij - 2 chi_ij (the potential of `TablesStress`).
 G2  G^0i = 0.
 G3  G^00 = -(1 + 4U + 6U^2 + 4 u v), U = u + v; no charge: -(1 + 4U + 7U^2), the textbook's 7
     (quoted from memory).

## Set-up
Symbols for u, v and the six entries of chi (trace fixed), an order counter e, exact inverse and
determinant of the 4 by 4 metric, series to second order (sympy).

## Results
 G1  HELD exactly (difference: the zero matrix).
 G2  HELD.
 G3  HELD: -(1 + 4(u+v) + 6u^2 + 16uv + 6v^2) = -(1 + 4U + 6U^2 + 4uv); no charge -(1 + 4W + 7W^2).
 Exact, no repair: G^11 = 1 - u v; (-G^00) G^11 = (1+u)^4 (1+v)^4 = L^4.

## What it says
This afternoon's potential is the textbook's variable, to the order we have, with the right
numbers. So "feeding the stress back sums to Einstein's equations" is the textbook's exact
identity for that variable plus the fact that our potentials are that variable. Lean:
`Gothic.lean` (the exact pieces). Not done: the identity itself in Lean; the second order in Lean.
