# Run 2548: SI's seven defining constants on the cube, and the electrical laws

## Searched first
Run 2547 (CRY-NEW-365) placed c, hbar, G, k_B, charge (alpha) and the mole. Coulomb had been missing from the cube
because its SI constant eps_0 had no corner. Question: what else of the SI is missing?
`registry.py find` / `seen.py` for "caesium hyperfine", "candela luminous efficacy", "von Klitzing", "Josephson",
"Faraday constant": no record; seen.py finds run 1945 (a caesium hyperfine line carries m_e/m_p to the first power, an optical line does not). Nothing else.

## The SI's seven defining constants (2019)
Delta nu_Cs (the second), c (the metre), h (the kilogram), e (the ampere), k_B (the kelvin), N_A (the mole),
K_cd (the candela). G is not among them (measured), nor eps_0 or mu_0 (since 2019 measured through alpha).

## Predictions (before the code)
1. c, h, k_B, e are on the cube: c, hbar, k_B as roots, e through e^2/eps_0 on hbar's root with alpha.
2. N_A and K_cd each come with their own base unit (mol, cd): no pure number from either. The mole is a count, the
   candela the eye's weighting (the observer), neither a link.
3. Delta nu_Cs adds no unit and exactly one pure number (e.g. hbar Delta nu_Cs / (m_P c^2), or Delta nu_Cs t_P):
   a property of one atom, fixed by the masses and alpha, which the cube does not hold. The cube is complete for
   the SI: every SI constant is a link's diagonal, a count, the observer, or an in-between number (alpha, masses).
4. The electrical laws: Ampere's (mu_0 = 1/(eps_0 c^2)) and von Klitzing's R_K = h/e^2 sit at the hbar corner with
   alpha (R_K = mu_0 c / (2 alpha), CODATA within 3 sigma); Faraday F = N_A e (a count of charges, no constant of the
   cube: exact); the gas law R = N_A k_B at the k_B corner. Josephson K_J = 2e/h and the flux quantum h/2e carry
   charge to the first power: half a root, between the lattice points. CODATA: R_K K_J^2 = 4/h exactly.

## Results (physics/links.py, physics/cube.py; tests/test_links.py tests 6 and 7, red first on SI_DEFINING)
1-3 HELD. The SI's seven defining constants each have a place (links.SI_DEFINING): c, h, k_B roots of the cube;
   e through alpha; N_A and K_cd each bring their own base unit and no pure number (a count; the eye, the observer);
   Delta nu_Cs brings no unit and one pure number, a line of one atom set by the masses and alpha (run 1945: a
   caesium hyperfine line carries m_e/m_p to the first power). Nothing of the SI is missing from the cube: what is
   not a link's diagonal is a count, the observer, or an in-between number (alpha, the masses).
4 HELD. R_K = h/e^2 and K_J = 2e/h agree with CODATA to 1e-9; R_K = mu_0 c/(2 alpha) within 3 sigma; F = N_A e;
   R_K K_J^2 = 4/h. Ampere, von Klitzing and the gas law added to the cube's laws (hbar, hbar, k_B corners);
   Josephson carries charge to the first power and has no corner (half a root). Cube page: a cell for the
   electrical standards.

## Limits
- The cube's corners are what the constants allow; which in-between numbers (alpha, the masses) the machine
  supplies is the work of the other sheets.

## Part 2: the derived units over the links (test 8)
The machine's units are the four links (time, length, mass, temperature); current comes from Coulomb (eps_0 as
the unit, Heaviside's choice: charge^2 = energy x length; the elementary charge (4 pi alpha)^(1/2)). The mole is a
count, the candela the eye, Celsius the kelvin moved by an offset the observer chose (links.NOT_LINKS).
Over (T, L, M, Theta), with the power of alpha a unit carries when read in elementary charges:
Hz (-1,0,0,0); N (-2,1,1,0); Pa (-2,-1,1,0); J (-2,2,1,0); W (-3,2,1,0), all whole.
Charge squared, whole: ohm (1,-1,0,0) alpha^-1 (resistance is an inverse speed), S (-1,1,0,0) alpha (a speed),
F (0,1,0,0) alpha (capacitance is a length, as in Gaussian units), H (2,-1,0,0) alpha^-1.
Charge once, half: C (-1,3/2,1/2,0) alpha^1/2; A (-2,3/2,1/2,0); V (-1,1/2,1/2,0) alpha^-1/2; Wb (0,1/2,1/2,0);
T (0,-3/2,1/2,0).
Found while writing the test (the whole/half split was predicted; the vectors were read off after).
