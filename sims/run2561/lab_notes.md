# Run 2561: the rotation sheet: the units' frame on one page, each textbook quantity rotated from the links into SI

One of the three sheets that replace the skewed big sheet. Module `physics/rotation_sheet.py`, tests
`tests/test_rotation_sheet.py`, builder `tools/rotation_sheet.py` (writes `sheets/rotation.tex`, compiles
`sheets/rotation.pdf`, one A3 page).

## Searched first
- `registry.py find`: "24-cell": CRY-118, CRY-128 (Lean: the 24 roots of a four are a 24-cell, the eight roots meeting a
  place the cube round a vertex; about E8's fours, not the units' D4), CRY-123, CRY-018. "Planck units": CRY-356 (open,
  Lambda l_P^2), CRY-582 (the link is 0.87 Planck lengths), CRY-1233 (counts on a dark shell); none on the units' frame.
  "triality": CRY-061, CRY-120 (E8's two fours and the turn of order three between them), CRY-294, CRY-310; none on the
  units' D4. "links": old-map records on amounts on links (BOT-002, BOT-089 ...); none on the units.
- `seen.py`: "Planck units D4", "rotation SI links", "24-cell tesseract": nothing.
- Runs 2545 to 2548 (`physics/units.py`, `physics/si.py`, `physics/cube.py`) built the frame: the four links, the
  constants as D4's roots, triality, Coulomb with alpha, the SI's defining constants, the derived units. Run 2557
  (`physics/unskew.py`) placed the big sheet's rows on the links. `tools/hypercube.py` draws the same lattice as a
  turnable tesseract.
- New here: the frame on one printed page; the projection on F4's Coxeter plane, where triality is a turn; every
  textbook quantity with its vector, shell, roots, constants, alpha power, SI form and Planck size in one table, each
  size checked against the product of `si.in_si`; resistance as an inverse velocity whose Planck size is the vacuum
  impedance.

## Predictions (before the code)
1. The 24 roots, 8 links and 16 half links are F4's 48 roots (long and short); on F4's Coxeter plane they fall on four
   rings of twelve, none on another, and the Coxeter element (order 12) is a triality, a turn by a twelfth.
2. D4's own Coxeter plane overlays the three classes (they are carried onto one another by a diagram symmetry that
   fixes that plane).
3. Every Planck size equals the product of `si.in_si` to the vector's exponents (eps_0^(n/2) for n amperes), and the
   product of CODATA's constants over the constants column.
4. Charge is half of hbar c's vector with alpha^(1/2); e / sqrt(eps_0 hbar c) = sqrt(4 pi alpha).

## Results
1. Held. Computed with floats: roots on radii 0.650 and 1.256, links and half links on 0.460 and 0.888 (ratio 2 cos 15
   degrees), 48 distinct points. The product of the mirrors of F4's simple roots (e2 - e3, e3 - e4, e4,
   (e1 - e2 - e3 - e4)/2), taken last to first, has order 12, keeps D4 and carries links to even to odd half links
   (exact, Fractions); it turns the plane by +30 degrees at every one of the 48 points (test). Taken first to last it
   carries links to the odd half links: the order of the product picks the direction of the turn. Its fourth power is
   a triality with no fixed vector, unlike `units.triality()`, which fixes a plane.
2. Held: on D4's Coxeter plane (order 6, two orders of its simple mirrors tried) the roots fall on 12 points and each
   class on a hexagon with two vectors at the centre, and the three classes on the very same seven points; on the
   rotation plane of `units.triality()` each class falls on 4 points. F4's plane is the only one
   of the three with no overlap, so it was chosen.
3. Held for all 27 rows to 1e-12.
4. Held to 1e-9 (CODATA 2022). Resistance is minus c's root, (1, -1, 0, 0): its Planck size 1/(eps_0 c) = 376.73 ohm is
   CODATA's characteristic impedance of vacuum (1e-9), and conductance is c's root. Capacitance is eps_0 times a length
   (the Gaussian capacitance is a length). Magnetic flux is (0, 1/2, 1/2, 0), half of hbar/c's root, shell 1/2: the
   flux quantum's place (run 2548: Josephson's constant half a root).

## The table
quantity, vector over (T, L, M, Theta), |v|^2, over the roots (c, hbar/c, G/c^2, k_B/c^2), over the constants, alpha,
SI form, Planck size: in the PDF and in `rotation_sheet.quantities()`. The links T, L, M, Theta (shell 1); the four roots
(shell 2); frequency 1, momentum 3, energy 9, action 6, force 6, power 14, pressure 6, area 4, volume 9; entropy 10
(k_B; in k_B a count of nats, at the origin in unskew); charge 7/2, current 13/2, voltage 3/2, resistance 2,
conductance 2, capacitance 1, inductance 5, magnetic flux 1/2, magnetic field 5/2.

## Choices
- Orientation: the plane's basis is built from e_L (a + i b = sum_k e^(i k pi/6) c^k e_L), turned so L points up; T
  falls on the right, c's root at upper left.
- The four roots appear as rows of their own (velocity is c's root); action and entropy carry hbar and k_B.
- Entropy is shown with k_B's vector (its SI unit J/K); the row says that read in k_B it is a count, as unskew has it.
- Charge enters SI through eps_0 (Heaviside: eps_0 = 1 in the links' frame). The Planck charge here is
  sqrt(eps_0 hbar c), and e = (4 pi alpha)^(1/2) of it.
- The only CODATA read in the module is eps_0; all else comes from `si.in_si` and `si.value`.
- `tests/run_all.py` was not touched (another agent's file): the new test module still needs its line there.

## Tests
`test_rotation_sheet` (9 tests) red first (no module), then green; `test_sides` green; `test_config`'s typed-constant
scan green. The page compiles to one A3 page.

## Limits
- The projection's coordinates are floats (cos and sin of multiples of 30 degrees); the classes, the Coxeter element and
  every vector are exact.
- The derived units follow `units.derived()` (Heaviside's choice for eps_0); in Gaussian units the alpha powers are the
  same and only the factor 4 pi moves.
