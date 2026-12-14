# Run 2560: the views sheet, the cube of physics unwrapped onto one page in the modem's u

One of three sheets that replace the skewed big sheet (with the machine sheet and the rotation sheet). Module
`physics/views_sheet.py`, tests `tests/test_views_sheet.py` (9 tests, about 3 s with the compile), tool
`tools/views_sheet.py` (writes and compiles `sheets/views.tex`).

## Searched first
- `registry.py find`: "cube of physics" 1 record (CRY-NEW-362, the cube in code, run 2545); "corner law" 2
  (CRY-NEW-362, CRY-NEW-363 the rotated cube on the links); "kinematical algebras" 1 (CRY-NEW-364, run 2546: the c
  axis as P1(F2), Carroll, Lorentz, Galilei, x = c^2, x -> 1/x as u -> -u); "Bronstein", "views sheet", "Okun cube":
  0 records. The plain word "cube" hits 193 records, nearly all old-map gate and lattice cubes, none a sheet.
- `seen.py` "cube corner": old-map lines (the screw of period 3, the cube of neighbours), nothing on a sheet of views.
- CRY-NEW-370 (run 2557, `unskew.py`) places the big sheet's view columns at cube corners and names "the views in u"
  as one of the unskewed sheets to build: this run is that sheet.
- New here: the four axes in u on one page; every law of `cube.LAWS` placed on all four axes, c included; the named
  theories placed by laws or by algebras; the in-between laws on their edges; a check of `unskew.column_place`.

## What was tested, predicted before running
- 81 corners, the centre all ones, x -> 1/x as u -> -u (the corner set and the c axis's names under
  `kinematics.DUALITY`). Predicted to pass by construction.
- Every corner law of `cube.LAWS` (28) once at its `cube.corner`, every in-between law (4) off the corners on one edge.
- Newton and Einstein where `column_place` puts their columns; Schroedinger and the Boltzmann factor predicted to
  differ on c (their forms carry no c), and they do.
- Outer pair: predicted c and hbar.

## The choices
- **u on each axis.** `u_of_x(x) = (x - 1)/(x + 1)`, checked against `kinematics.u_of_x` at 0, 1, oo and against the
  modem's `phi_of_u` (x = e^(2 phi)) at three finite x. On the c axis x = c^2 (run 2546); the three points are the same.
- **hbar, G, k_B.** `cube.corner` is the support of the law's groups: a constant carried stands at x = 1 (u = 0), one
  not carried at x = 0 (u = -1), as `unskew.column_place` reads it. No law stands at x = oo of these three; those
  ends carry the words of `kinematics.LIMITS` (hbar -> oo open, G -> oo ultra-local, k_B -> oo open).
- **c.** `cube.py` takes c = 1 as the unit and has three axes. The fourth: c enters physics as 1/c (Galilei's [K, P]
  vanishes as c -> oo), so a law whose textbook form carries no c holds in the slow limit, u_c = +1 (Galilei); one that
  carries c stands at u_c = 0 (Poincare). This is Okun's cube, whose axis is 1/c, and `unskew`'s Newton at c -> oo.
  `NO_C` lists the twelve laws whose form (the comment beside each law in `cube.py`) carries no c: Newton, de Broglie,
  Heisenberg, Schroedinger, von Klitzing (R_K e^2 = 2 pi hbar), ideal gas, Fermi energy, Boltzmann factor,
  equipartition, COW, Jeans, thermal wavelength. Coulomb and Ampere carry c as `cube.py` writes them (alpha hbar c).
  No law stands at c -> 0: that point is named by Carroll's algebra alone.
- **In-between.** One formula for every law: u_i = |p_i| / max_j |p_j| - 1, p the primitive exponents over
  (hbar, G, k_B), the largest over a law's groups. On a corner law it gives `cube.corner` exactly (tested on all 28);
  on the four in-between laws one entry falls strictly between -1 and 0. The sign is dropped, as `cube.corner` drops
  it. The suggested signed reading (entries as u) would put every corner law with a -1 entry (Boltzmann factor,
  Unruh, COW, Planck mass, ...) at x = 0, off its `cube.corner`, so it was not used.
- **Outer pair c and hbar.** `outer_pair_scores()` counts, for each pair put outside, the named theories that stand
  at the inner origin of their block (the other two constants at 0): (c, hbar) 6 (Carroll, special relativity,
  Galilei, quantum mechanics, Dirac, quantum electrodynamics), (c, G) 5, (c, k_B) 4, the three pairs without c 1 each.
  With c and hbar outside, the outer grid reads as the four mechanics (Galilei, special relativity, Schroedinger,
  Dirac), and inside each block G and k_B switch gravity and heat on: general relativity one step right of special
  relativity, Newton one step right of Galilei, statistical mechanics one step up, Hawking one step diagonal from
  Dirac, at the centre.
- **Names.** Only where laws of `cube.LAWS` put them (all of a name's laws at one corner, tested) or a kinematical
  algebra (Carroll, Poincare, Galilei from `kinematics.c_axis`, with hbar = G = k_B at 0).

## Results
- 81 corners; 10 hold laws (28 corner laws), 13 hold a name.

| corner (u_c, u_hbar, u_G, u_kB) | name | laws |
|---|---|---|
| (-1, -1, -1, -1) | Carroll | none |
| (0, -1, -1, -1) | special relativity (Poincare) | none |
| (+1, -1, -1, -1) | Galilei mechanics | none |
| (0, -1, 0, -1) | general relativity | Einstein, Schwarzschild, Tolman |
| (+1, -1, 0, -1) | Newton's gravity | Newton |
| (0, 0, -1, -1) | Dirac; quantum electrodynamics | Dirac, Compton; Coulomb, Ampere |
| (+1, 0, -1, -1) | quantum mechanics | Schroedinger, Heisenberg, de Broglie, von Klitzing, Fermi energy |
| (+1, -1, -1, 0) | statistical mechanics | ideal gas, Boltzmann factor, equipartition |
| (0, 0, -1, 0) | black-body radiation | Planck's law, Wien, Unruh, Bekenstein bound |
| (0, 0, 0, -1) | the Planck units | Planck length, Planck mass, alpha_G, Chandrasekhar |
| (+1, 0, 0, -1) | gravity in quantum mechanics | COW |
| (+1, -1, 0, 0) | self-gravitating gas | Jeans |
| (0, 0, 0, 0) | the machine; black-hole thermodynamics | Hawking temperature, Bekenstein-Hawking |

- The centre, the machine (c = hbar = G = k_B = 1), holds black-hole thermodynamics: Hawking's temperature and the
  Bekenstein-Hawking entropy are the only laws that carry all four constants.
- In-between, on edges: Stefan-Boltzmann (0, -1/4, -1, 0), on the hbar edge from (c, k_B) to (c, hbar, k_B), three
  quarters of the way to black-body radiation; Hawking's luminosity and lifetime both (0, -1/2, 0, -1), halfway on the
  hbar edge from general relativity to the Planck units; the thermal wavelength (+1, 0, -1, -1/2), halfway on the k_B
  edge up from quantum mechanics. All four lie along hbar or k_B, so with c and hbar outside they are vertical lines.
- Against `unskew.column_place`: Newton (+1, -1, 0, -1) and Einstein (0, -1, 0, -1) stand at the Newtonian and the
  relativistic columns; Dirac stands at the quantum column. Schroedinger and the Boltzmann factor differ on c alone:
  u_c = +1 here (their forms carry no c), u_c = 0 in `column_place`, which puts the quantum and the statistical
  columns at c = 1. The statistical column's corner (c = 1, k_B) holds no law of `cube.LAWS`: every statistical law
  there carries no c. If `unskew.SLOW` is to follow the laws, the quantum column splits (Dirac at c = 1, Schroedinger
  at c -> oo) and the statistical column moves to c -> oo.
- Empty: 68 corners carry neither law nor name; every corner at u = +1 on hbar, G or k_B and every corner at c -> 0
  beside Carroll's own.

## Named and not placed
Quantum field theory in general (no law beyond Dirac and alpha hbar c); Maxwell's classical electromagnetism (cube.LAWS
writes Coulomb and Ampere with alpha hbar c, which puts them at hbar); quantum statistical mechanics (its corner holds no
law; its law is the in-between thermal wavelength); relativistic statistical mechanics (the corner (c = 1, k_B) is
empty); ultra-local gravity at G -> oo (from the literature in `kinematics.LIMITS`, no law); hbar -> oo and k_B -> oo
(open); de Sitter, anti de Sitter, Newton-Hooke (the curvature axis R, not one of these four).

## Limits
- `NO_C` is read off the textbook forms beside `cube.LAWS` (the borrowed `textbook_law_groups`); config's
  `textbook_law_groups.used_by` lists only `cube.LAWS`. To carry it as borrowed: add `views_sheet.NO_C` to that
  `used_by` and `BORROWED_LAWS = ("textbook_law_groups",)` to `views_sheet.py` together (config not edited here).
- Where a law has two forms in its comment (von Klitzing: R_K e^2 = 2 pi hbar and R_K = mu_0 c / (2 alpha)), the form
  whose constants match the group was taken: no c.
- The c axis rule places a law at the least it needs, as `cube.corner` does for hbar, G, k_B: a law at c -> oo is not
  thereby false at c = 1 (the ideal gas holds for a relativistic gas too).
- The test is not yet in `tests/run_all.py` (not edited here).
- Page: one A3 landscape page, checked at 60 and 150 dpi: labels do not collide; the in-between labels run along their
  lines in a lane at the right of each cell; the top third and the left third of the page are empty corners.
