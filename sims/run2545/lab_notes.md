# Run 2545: the cube of physics in code: corner laws multiply by XOR, in-between laws do not

## Searched first
- `registry.py find`: "Fano plane" (CRY-899: E16's eight links, seven quaternion sub-stages of an octonion table, any
  two sharing two links; CRY-906, the order of the seven moves), "octonion" (BOT-092, BOT-102 …), "Hamming code"
  (CRY-394, in Lean: the extended Hamming code over F2 lifts to E8, all 240 roots; CRY-389), "XOR" (old-map records,
  none on units), "dimensional analysis exponents", "Carroll", "kinematical algebra contraction", "large numbers
  Dirac", "dimensionless constants units": none. CRY-356 (open): the dimensionless Lambda l_P^2. CRY-582: the link
  is 0.87 Planck lengths.
- New here: the constants and the laws as vectors of exponents; a law's corner; the XOR rule.

## The definitions
- A constant is its vector of exponents over the base units (M, L, T, Theta). Rows c, hbar, G, k_B: determinant 2.
- A law is the set of its dimensionless groups (Buckingham). In each group the constants hbar, G, k_B (c = 1) appear
  with an exponent vector e in Z^3; a group is defined up to a power, so take e primitive (divide by the gcd).
- The law's corner is the union of its groups' supports (which constants appear): a vertex of the cube {0,1}^3.
- A **corner law**: every group's primitive vector has entries in {-1, 0, +1}. Then the support equals the parity
  e mod 2, and parity is additive: the product of two groups has parity a XOR b. So corner laws multiply by XOR: the
  product of two corner groups, when it is again a corner group, sits at a XOR b. That part is algebra.
- An **in-between law**: some group's primitive vector has an entry beyond +-1 (Stefan-Boltzmann's k_B^4/hbar^3).

## Predictions (before the code)
1. det(c, hbar, G, k_B) = 2 over (M, L, T, Theta); with Lambda one dimensionless group, Lambda hbar G/c^3, and no
   other (the kernel is one line).
2. Of about 25 textbook laws, the corner laws are the "first" laws (Newton, Schwarzschild, Einstein's 8 pi G,
   Compton, de Broglie, Heisenberg, Dirac, Boltzmann's factor, equipartition, Unruh, Hawking's temperature,
   Bekenstein-Hawking, Bekenstein's bound, Wien, Planck's law, COW, alpha_G, the Planck units, Chandrasekhar's mass
   after the reduction, Fermi's energy, Jeans' length); the in-between laws are those that integrate over a
   continuum: Stefan-Boltzmann (over the spectrum: 4 and 3), Hawking's luminosity and lifetime (over the mass lost:
   2 and 1), the thermal wavelength (Sackur-Tetrode, over phase space: 2 and 1).
3. Smarr: Hawking's T times Bekenstein-Hawking's S lands on the origin (no constant left) with the pure number 1/2.
4. Over all pairs of corner groups, every product or quotient that is a corner group sits at a XOR b (100 per cent,
   by the parity argument); the count of pairs that close is a number to report, not predicted.

## Results (physics/cube.py; tests/test_cube.py, 4 tests, red first on the import)
- Prediction 1 HELD: det(c, hbar, G, k_B) = 2; no pure number from the four; with Lambda exactly one,
  Lambda hbar G c^-3.
- Prediction 2 HELD: of 28 laws, 24 are corner laws and exactly the four predicted are in-between:
  Stefan-Boltzmann (-3, 0, 4), Hawking's luminosity (1, -2, 0) and lifetime (-1, 2, 0), the thermal wavelength
  (2, 0, -1). Each is a corner group taken with a multiplicity: an integral over a spectrum, a mass lost, phase space.
  Chandrasekhar (3, -3, 0) and Fermi (2, 0, 0) reduce to corner groups (the power is free).
- The corners filled by corner laws: hbar 6, hbar G 5, G 4, hbar k_B 4, k_B 2, hbar G k_B 2, G k_B 1 (Jeans);
  every one of the seven is occupied.
- Prediction 3 HELD: T_H S_BH has exponents (0, 0, 0) and coefficient 1/2 (Smarr): (1,1,1) XOR (1,1,1) = origin.
- Prediction 4 HELD: of 600 products and quotients of pairs of corner groups, 375 are again corner groups as they
  stand, and all 375 sit at the XOR of the two corners. This part is algebra (parity adds; for entries in -1, 0, 1
  parity is the support): the rule, stated in code.

## Limits
- The law forms are the textbooks' (config "textbook_law_groups", borrowed), 28 laws chosen by hand; the package's
  own derivations of each law should give its groups.
- A group is taken up to a power; a law with several groups is a corner law only if every group is.
- Charge (alpha) and the masses are not axes yet; Lambda is in the units but not a cube axis.

## Next
E16's eight links as the cube's corners (CRY-899): the octonion units e_v, v in F2^3, multiply as e_u e_v =
+- e_(u XOR v); the seven quaternion sub-stages are the planes through the origin; the link they all share is c = 1.

## Part 2: the rotated cube (Tom: hbar, G, k_B are compound; turn the cube and the links appear)
Found in exploration (scratchpad, before any test), then written as test 5; so no prediction was made in advance.
- With c = 1 the links are length, mass, temperature and the constants are their diagonals:
  hbar = L M, G = L/M, k_B = M/Theta, roots e_i +- e_j of D3 (= A3). Gram ((2,0,1),(0,2,-1),(1,-1,2)): hbar and G are
  the two diagonals of the length-mass face at right angles. The Planck units are the half sums (l_P^2 = hbar G,
  m_P^2 = hbar/G, T_P^2 = hbar/(G k_B^2)): the 1/2 in them is the 45-degree turn, and det 2 is the face's diagonal
  square.
- A search over all integral changes of the unit basis finds 9216 bases with c, hbar, G, k_B as D4 roots and 24 Gram
  patterns: without a metric on the units the D4 shape alone is basis-dependent. The basis above is the plain one
  (length, mass, temperature, each of length one), not chosen.
- Of 24 corner laws, 23 sit on a root or a doubled link (Planck length, Planck mass, COW, alpha_G, Chandrasekhar).
  Five of the six positive roots hold laws: hbar, G, k_B, hbar/k_B (Unruh, Wien, Bekenstein's bound), hbar/(G k_B)
  (Hawking's temperature, Bekenstein-Hawking). The sixth, G k_B (L/Theta), holds none of the 28: an empty root.
  Jeans (k_B/G, over the links L^-1 M^2 Theta^-1) is the one corner law on neither.
- The in-between laws land on neither (Stefan-Boltzmann -3L + M - 4 Theta, and so on).
