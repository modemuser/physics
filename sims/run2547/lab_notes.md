# Run 2547: time as the fourth link, triality, Coulomb on the cube, Avogadro as a given

## Searched first
`registry.py find` and `seen.py`: "Avogadro", "Coulomb constant epsilon", "spinor class D4": nothing; no module of
the package uses moles. "triality": 19 records; nearest CRY-061 (Lean): E8 holds two D4 ("the two fours"),
240 = 24 + 24 + 192, the 192 in three blocks of 64, each 8 by 8, carried onto one another by a turn of order three.
New here: the units' own D4, its three classes of eight, charge and the mole placed on it.
Builds on run 2545 (CRY-NEW-362, 363: the cube; hbar = L M, G = L/M, k_B = M/Theta with c = 1) and run 2546
(CRY-NEW-364: the c axis is P1(F2)).

## What is tested
A. Time restored as the fourth link. Over (T, L, M, Theta) the constants with their powers of c,
   c = L/T, hbar/c = L M, G/c^2 = L/M, k_B/c^2 = M/Theta, are roots e_i +- e_j of D4.
B. The rotation between the machine's links and the standard view: a link is a half sum of constants, so the
   links rotated into the textbook constants are the Planck units: L = sqrt(hbar G/c^3), T = sqrt(hbar G/c^5),
   M = sqrt(hbar c/G), Theta = sqrt(hbar c^5/G)/k_B.
C. Triality: D4's dual has three classes of eight shortest vectors (the links +-e_i; the half links
   (+-1 +-1 +-1 +-1)/2 with an even and an odd number of minus signs), and a map of order three that keeps D4 and
   carries each class to the next.
D. Coulomb: with charge, current is a fifth unit and e, eps_0 two more constants; exactly one new pure number,
   e^2/(4 pi eps_0 hbar c) = alpha, and from CODATA's e, eps_0, hbar, c it equals CODATA's alpha. Coulomb's law sits at
   the hbar corner: e^2/(4 pi eps_0) = alpha hbar c, the root of hbar with the in-between number alpha.
E. Avogadro: the mole is a count; N_A and amount of substance add one constant and one unit together, so no new pure
   number. Given values: N_A k_B = R and N_A m_u = M_u (CODATA).

## Predictions (before the code)
1. A: det 2, Gram det 4, the four a basis of D4 (24 roots).
2. B: the rotation gives exactly the Planck units' exponents (halves), and Planck's length from CODATA is
   1.6e-35 m (the order; the value is CODATA's own product, not typed).
3. C: 8 + 8 + 8, and an orthogonal map of order 3 (a Hadamard half matrix times a sign) permutes them.
4. D: one pure number, alpha; agreement to CODATA's uncertainty (1.6e-10 relative). Charge itself, any power of c
   times sqrt(hbar c), is not in D4's dual: charge is half of a root, off the lattice.
5. E: count unchanged; N_A k_B = R exact; N_A m_u = M_u to its uncertainty.

## Results (physics/links.py; tests/test_links.py, 5 tests, red first on the import)
1. HELD: over (T, L, M, Theta) c, hbar/c, G/c^2, k_B/c^2 are (-1,1,0,0), (0,1,1,0), (0,1,-1,0), (0,0,1,-1);
   determinant -2, Gram determinant 4; the lattice holds the 24 roots of D4.
2. HELD: rotated into the standard view the links are the Planck units, T = sqrt(hbar G/c^5) = 5.39e-44 s,
   L = sqrt(hbar G/c^3) = 1.62e-35 m, M = sqrt(hbar c/G) = 2.18e-8 kg, Theta = sqrt(hbar c^5/G)/k_B = 1.42e32 K
   (CODATA's constants).
3. HELD: 8 + 8 + 8 shortest vectors in D4's dual; the half Hadamard matrix times the sign of the last link has order
   3, keeps D4's roots, and carries links -> even halves -> odd halves -> links.
4. HELD: with current and e, eps_0 the one new pure number is e^2/(eps_0 hbar c); e^2/(4 pi eps_0 hbar c) equals
   CODATA's alpha within 3 sigma. e^2/eps_0 sits on hbar's root. Charge itself (sqrt of it, times any half power of c)
   is never in D4's dual: charge is half a root, off the lattice; alpha is the number between charge squared and hbar.
5. HELD: N_A adds no pure number (the mole comes with it); N_A k_B = R to 1e-9; N_A m_u = M_u within 3 sigma.
- Coulomb added to the cube's laws (physics.cube.LAWS, at the hbar corner) and to the cube page of the cheat sheet
  (two cells: e^2/4 pi eps_0 = alpha hbar c; the net's 1s, run 2537). It was missing: the cube's axes were hbar, G,
  k_B, and Coulomb's SI constant eps_0 had no corner; run 2536's Coulomb from the net never got a sheet cell.

## Slips
- First try missed alpha by 4 sigma: CODATA prints hbar cut off at ten digits ("1.054 571 817..."), 6e-10 short.
  links.value("hbar") takes h/2 pi from the exact h.
- Sign of the pure-number vector: normalised to charge at a positive power.

## Limits
- The powers of c in the roots (hbar/c, G/c^2, k_B/c^2) are the ones that make each a root; with c = 1 they vanish.
- Which half-link class, if any, is physical is open; charge is not in any of the three.
- Lead: the units' D4 as one of E8's two fours (CRY-061), the three classes of eight as its three blocks.

## Next (direction, 14 Dec)
The machine in the links' form (time, length, mass, temperature), with the textbook tests rotating it into the
standard view; Avogadro as a given count where tests compare per-mole values.
