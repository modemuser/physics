# Run 2564: the views sheet folded to Okun's cube with heat, 16 cells, every axis with its physics on [0, 1]

Follows run 2560 (CRY-NEW-372). Module `physics/views_sheet.py`, tests `tests/test_views_sheet.py` (12 tests, about
3 s with the compile), tool `tools/views_sheet.py` (writes and compiles `sheets/views.tex`).

## Searched first
- `registry.py find Okun cube theories`: 0 records. `find tesseract`: 0. `find views sheet`: CRY-NEW-372 (run 2560, the
  81-corner sheet), CRY-NEW-370 (run 2557, the views in u named as a sheet to build), CRY-NEW-251 (the first cheat
  sheet), CRY-NEW-351 (the E series table). Run 2546 (CRY-NEW-364): the c axis as P1(F2), x = c^2, x -> 1/x as u -> -u.
- New here relative to run 2560: the c axis flipped to 1/c; the half x -> oo cut away and stated in one note; 16 cells
  in place of 81; every cell named (laws, an algebra, or the literature); every law written as its textbook formula on
  the page, with a test that a formula carries exactly the constants of its place; Okun's eight names on the k_B -> 0
  cells; the big sheet's view columns tagged on their cells.

## Why the change
Run 2560's page had its top third (hbar -> oo) and its left third (c -> 0) empty, and they stay empty: no law of
cube.LAWS has an entry u > 0. In u the points 0, 1, oo stand at -1, 0, +1 in equal steps, and the drawing showed that
one half is empty. Writing c as 1/c puts every axis's physics on [0, 1]: for each X in (1/c, hbar, G, k_B), x = 0 is
the limit where X drops out (Galilean, classical, non-gravitational, thermodynamics without fluctuations) and x = 1 the
machine's unit. On the 1/c axis x = 1/c^2, the mirror image of run 2546's x = c^2.

## Predicted before running
- 16 cells {-1, 0}^4; shifted by 1/2 they are (+-1/2)^4, the rotation sheet's 16 half links.
- No law lost by the cut (every law has u <= 0 on every axis).
- Cells holding a law: 10 of 16 (the same ten corners as run 2560, as no law stood in the cut-away half). Named by
  laws or algebra: 12 (run 2560's 13 less Carroll, which moves to the cut-away note). Empty of both: 4, to be filled by
  the literature: relativistic statistical mechanics, quantum statistical mechanics, (c, G, k_B), (hbar, G, k_B).
- Outer pair: still 1/c and hbar, now 5 named theories at the inner origin (Carroll is gone), the runner-up 4.
- Thermal wavelength: u_1/c flips from +1 to -1; Stefan-Boltzmann and Hawking unchanged.

## Results (all predictions held)
Cells as (u_1/c, u_hbar, u_G, u_kB); u = -1 is x = 0, u = 0 is x = 1. Outer columns 1/c, outer rows hbar; inner
columns G, inner rows k_B.

| cell | name | laws (textbook forms on the page) |
|---|---|---|
| (-1,-1,-1,-1) | Galilei mechanics; Okun NM | none in cube.LAWS; F = m x'' on the page |
| (0,-1,-1,-1) | special relativity; Okun SR | none in cube.LAWS; E^2 = p^2c^2 + m^2c^4 on the page |
| (-1,-1,0,-1) | Newton's gravity; Okun NG; the big sheet's Newtonian column | F = G m1 m2 / r^2 |
| (0,-1,0,-1) | general relativity; Okun GR; the relativistic column | r_s = 2GM/c^2, G_mn = 8 pi G T_mn / c^4, T sqrt(g00) = const |
| (-1,0,-1,-1) | quantum mechanics; Okun QM | p = hbar k, dx dp >= hbar/2, Schroedinger, R_K = 2 pi hbar / e^2, E_F = hbar^2 (3 pi^2 n)^(2/3) / 2m |
| (0,0,-1,-1) | Dirac, quantum electrodynamics; Okun QFT; the quantum column | lambda = hbar/(mc), Dirac, F = alpha hbar c / r^2, Ampere |
| (-1,0,0,-1) | gravity in quantum mechanics; Okun NQG | COW: dphi = m g h t / hbar |
| (0,0,0,-1) | the Planck units; Okun TOE | alpha_G = G m^2/(hbar c), l_P^2 = hbar G / c^3, m_P^2 = hbar c / G, Chandrasekhar |
| (-1,-1,-1,0) | statistical mechanics | pV = N k_B T, P ~ e^(-E/k_B T), <E> = k_B T / 2 |
| (0,-1,-1,0) | relativistic statistical mechanics (literature: Juettner 1911, f ~ e^(-sqrt(p^2c^2+m^2c^4)/k_B T)); the big sheet's statistical column | none in cube.LAWS |
| (-1,-1,0,0) | self-gravitating gas | Jeans: lambda_J^2 = pi k_B T / (G rho m) |
| (0,-1,0,0) | thermodynamics in general relativity (literature: Tolman, Ehrenfest 1930) | none in cube.LAWS: k_B cancels from Tolman's law, which cube.LAWS puts at general relativity |
| (-1,0,-1,0) | quantum statistical mechanics (literature: Einstein 1907, Bose 1924, Fermi and Dirac 1926; <n> = 1/(e^(hbar Omega / k_B T) - 1)) | none in cube.LAWS; with c it is Planck's law, one cell right |
| (0,0,-1,0) | black-body radiation | T = hbar a/(2 pi c k_B), Wien, Planck's law, S <= 2 pi k_B R E/(hbar c) |
| (-1,0,0,0) | self-gravitating quantum gas (literature: Fowler 1926; k_B T_max ~ G^2 M^(4/3) m_p^(8/3) m_e / hbar^2) | none in cube.LAWS |
| (0,0,0,0) | the machine; black-hole thermodynamics | T_H = hbar c^3/(8 pi G M k_B), S = k_B c^3 A/(4 G hbar) |

- In-between, on edges: Stefan-Boltzmann sigma = pi^2 k_B^4/(60 hbar^3 c^2) at u_hbar = -1/4, from relativistic
  statistical mechanics up to black-body radiation; Hawking's luminosity P = hbar c^6/(15360 pi G^2 M^2) and lifetime
  t = 5120 pi G^2 M^3/(hbar c^4) at u_hbar = -1/2, from general relativity to the Planck units; the thermal wavelength
  lambda_th^2 = 2 pi hbar^2/(m k_B T) at u_kB = -1/2, from quantum mechanics up to quantum statistical mechanics. Two
  of the four in-between laws end on cells that cube.LAWS leaves empty and the literature fills.
- outer_pair_scores: (1/c, hbar) 5 (Galilei, special relativity, quantum mechanics, Dirac, QED); (1/c, G), (hbar, G),
  (G, k_B) 4 each; (1/c, k_B), (hbar, k_B) 3 each. With hbar and G outside the outer grid would be Okun's own cube;
  1/c and hbar win by one.
- Every form in FORM_TEX carries exactly the constants of its place (c unless NO_C; hbar, G, k_B as cube.LAWS's
  groups), so NO_C is now checked against the written formula. The same check passes for the four literature laws and
  the two algebra laws.
- The mismatch of run 2560, resolved on the page (columns_note): the big sheet's columns stand at Newton's gravity
  (Newtonian), general relativity (relativistic), Dirac (quantum) and relativistic statistical mechanics (statistical),
  the last a cell with no law of cube.LAWS. Schroedinger and the Boltzmann factor carry no c and stand one cell left,
  at 1/c = 0: quantum mechanics and statistical mechanics. For the big sheet to follow its laws its quantum column
  splits (Dirac at c = 1, Schroedinger at 1/c = 0) and its statistical column moves to 1/c = 0 (unskew.SLOW and
  VIEW_LAWS, not edited here).
- The cut-away half, one note on the page (mirror_note, from kinematics.LIMITS and DUALITY): x -> 1/x, u -> -u,
  carries the sheet onto x -> oo, which meets it only at the machine; 1/c -> oo (c -> 0) is Carroll, the dual of
  Galilei; G -> oo ultra-local, the strong-coupling limit of general relativity; hbar -> oo and k_B -> oo open.
- Page: one A3 landscape page, checked at 60 and 200 dpi, no collisions; every cell holds text (rendered with pdftoppm -r 60).

## Tests
- test_views_sheet: 12 pass (red first on the new axes, then green).
- test_config: 4 pass (BORROWED_LAWS and config's `views_sheet.NO_C` unchanged).
- test_sides: fails on `physics.particles.pdg_views`, another run's untracked module in the same tree; views_sheet
  (which now reads unskew, application to application) has no wrong-way read.

## Slips
- The first token rule for a constant in a written form (a c or G not next to a letter) missed products such as 2GM
  and mc; replaced by taking out upright text and commands first, so every c and G left is the constant (G_mn, the
  Einstein tensor, kept out by its subscript).
- On the first render the big dots of the in-between laws touched their labels, and the right-hand k_B labels ran into
  the Hawking label and then off the page; moved.

## Limits
- The literature's laws in the four grey cells are borrowed formulas, written on the page, not in cube.LAWS; the
  self-gravitating quantum gas's formula is an order-of-magnitude estimate (virial temperature where electron
  degeneracy sets in), and its exponents (hbar^-2 G^2 k_B) would put it in-between, halfway up the k_B edge from COW.
- Okun's names for the eight k_B -> 0 cells are written from the literature (Okun 1991), not computed.
- Tolman's law: whether k_B belongs in it depends on whether temperature is written as an energy; cube.LAWS writes it
  with G alone.
