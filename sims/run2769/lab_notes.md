# Run 2769: the bit as a base unit, in place of temperature

Decision (16 Dec): the base units are (M, L, T, bit); entropy is counted in bits, temperature is derived, an energy
per bit, eps = k_B T ln 2 (Landauer's energy of one bit; the package's config "eps" is this eps).

## Searched first
- `git grep` for Theta / kelvin / k_B / base unit over src, tools, paper, sheets; for users of physics.math.units and
  physics.math.cube (rotation_sheet, unskew, views_sheet, hypercube tool, si, data.pdg/planck).
- Records CRY-NEW-362 (cube, det 2 over (M, L, T, Theta)), CRY-NEW-363 (rotated cube, k_B = M/Theta a root of D3),
  CRY-NEW-365 (D4 and triality), CRY-NEW-366 (SI's defining constants: k_B a root).
- Machine and modem: no k_B in machine/; in modem/ only phase_window_bits (Landauer heat, "heat_kT_units") and one
  error message in meeting_fluid. Run 2768 (branch run/2768) tests h = g/2 for "every bit of every root at most one
  bit": cross-referenced, not duplicated.

## Predicted (by hand, before code)
- Over (M, L, T, bit): k_B = (0, 0, 0, 1); the 4x4 is block diagonal, det = det_3(c, hbar, G over M, L, T) x 1 = -2
  (sign flips from +2 because the kelvin entry of k_B was -1). |det| = 2 sits wholly in c, hbar, G.
- The axes' lattice (c, hbar/c, G/c^2, k_B): D4 -> D3 + Z; det 2 and Gram 4 unchanged; roots 24 -> 12; triality goes.
- In bits k_B leaves every law (k_B^n -> (ln 2)^-n): Stefan-Boltzmann (-3,0,4) -> (-3,0,0) ~ (-1,0,0) and the thermal
  wavelength (2,0,-1) -> (2,0,0): both from in between to the corner hbar. Hawking luminosity and lifetime stay.

## Tests first (red)
- test_cube: determinant(c, hbar, G, k_B) == -2 FAILED (was +2 over Theta); the new bit tests failed on import of
  UNITS/in_bits.
- test_si: AXES == (T, L, M, bit) FAILED.
- test_sides: no k_B/kelvin/kT on the machine or modem side FAILED (modem/screen/__init__.py).
- test_est_thermodynamics: six new targets (Boltzmann S = log2 W, Landauer, Stefan-Boltzmann vs CODATA sigma,
  Bekenstein-Hawking A/(4 l_P^2 ln 2), Hawking eps_H = hbar c^3 ln 2/(8 pi G M), ideal gas p V = N eps/ln 2) FAILED
  (no physics.observer.matter.thermo.bits).

## Results (green)
- units: AXES (T, L, M, bit), SI_AXES (T, L, M, Theta) kept for the SI's frame; KELVIN = (-2, 2, 1, -1) over AXES.
  determinant 2, Gram 4; lattice_roots 12 (all bit = 0); to_standard("bit") = {k_B: 1}; in_si("bit") = k_B ln 2.
  SI frame: det -2, Gram 4, 24 roots, triality (three classes of eight) unchanged there.
- cube: UNITS (M, L, T, bit); det -2; det_3 over (M, L, T) -2. In between before: {Stefan-Boltzmann, thermal
  wavelength, Hawking luminosity, Hawking lifetime}; after: {Hawking luminosity, Hawking lifetime}. Origin (no
  constant) after: ideal gas, Boltzmann factor, equipartition. Every k_B corner folds onto the hbar-G face
  (Hawking temperature and Bekenstein-Hawking (1,1,1) -> (1,1,0); Jeans (0,1,1) -> (0,1,0); Unruh, Wien, Planck,
  Bekenstein bound -> hbar). Smarr eps_H S_bits = M c^2/2, ln 2 power 0. Rotated cube over (L, M, bit): Gram
  diag(2, 2, 1); every corner law on a root, doubled axis or origin (before: Jeans on neither).
- thermo targets: all six green; Stefan-Boltzmann within CODATA's sigma; ideal gas 101325 Pa to 1e-9 (CODATA
  molar volume printed to ten digits; first tolerance 1e-12 too tight against CODATA's R printed cut off: a slip,
  fixed by using the molar-volume row).
- machine/modem: phase_window_bits now counts bits only (fibre size, log2); the heat is information.heat (observer);
  law_landauer_heat and eps used only by the observer.

## Slips
- place_on_axes had no 'origin': constant-free laws came out 'neither'; added 'origin'.
- Name in docstrings tripped the forbidden-word scan; removed.

## Limits
- The rotation sheet and the hypercube page draw the SI's frame (D4, the 24-cell, triality); no drawing of the bit
  frame's D3 + Z is built. Their text now says it is the SI's frame.
- tools/check_forbidden.py fails on the base branch already (names in ~40 tools/tests files); this run adds none.

## Follow-up (train/hypercube, 16 Dec): the hypercube page in the bit frame
- Searched: tools/hypercube.py, its two tests (physics.tests.test_hypercube_page, tools/test_hypercube.py), the site
  words that describe the page (sh.ts_cube, sh.cube_desc), the book's cube section (it does not describe the page).
- Tests first (red): 11 of 12 page tests failed (no views, no moves, no bit frame); test_si's new test failed on
  si.dual_shortest missing.
- Package: units.in_lattice(v, axes) and units.dual_shortest(axes). Over the bit the dual's shortest vectors are the
  eight corners (+-1/2)^3 over (T, L, M), squared length 3/4 (D3's dual, BCC), one class of eight; in the SI's frame
  the 24 of D4's dual, as shortest_classes. The axes T, L, M are in the dual only; the bit's axis is in the lattice.
- Page: opens on (T, L, M, bit). The cube [-1, 1]^3 over (T, L, M), its twelve edge midpoints the twelve roots; the
  axes T, L, M doubled as cap apexes over its six faces (a rhombic dodecahedron, D3's analogue of the 24-cell: 24 cap
  edges, faces centred on the roots); the bit at +-e_bit undoubled; laws at cube.in_bits; the origin a point of its own
  (ideal gas, Boltzmann factor, equipartition); the cube of switches a right box, Gram diag(2, 2, 1). A table states
  the 12 laws that move (cube.corner changes), with corner and place in each frame and the power of ln 2. One switch
  (two radio buttons) shows the SI's tesseract as before, labelled the SI's frame, with triality.
- Green: physics.tests.test_hypercube_page 12/12, test_si, test_one_text, tools/test_hypercube.py.
- Limit: the rotation sheet still draws the SI's frame only.
