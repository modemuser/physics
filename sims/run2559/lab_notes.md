# Run 2559: the machine sheet

One of the three sheets that replace the big sheet (`cheatsheet.render_big`), which run 2557 found skewed: the holon's
fractions drawn at E1..E7, logarithms below the projection, numbers with no anchor in their storey. With
c = hbar = G = k_B = 1 every quantity is a pure number; the machine sits at the centre of the cube of views, where
every rate is 1, and units are only a distance from that centre. So the machine sheet carries no unit.

Module `physics/machine_sheet.py`; tool `tools/machine_sheet.py` (writes `sheets/machine.tex`, compiles
`sheets/machine.pdf` with tectonic); tests `tests/test_machine_sheet.py` (10 tests).

## Searched first
- `registry.py find`: "machine sheet" 0 records; "no units" 0; "cheat sheet" 4 (CRY-NEW-251 the concepts by layers,
  CRY-NEW-350 the constants page, CRY-NEW-351 the E series page, CRY-NEW-365 time as the fourth link); "overview"
  7, of which only CRY-NEW-351 (the E series E0..E16) is about the sheets.
- `seen.py`: "machine sheet" nothing; "cheat sheet" the same four records; "big sheet" and "unskew" CRY-NEW-370
  (run 2557, the audit); "pure numbers" HL-96 on the old map (sixteen pure numbers against measured values).
- New here relative to CRY-NEW-351 (the series page, one row a storey, typed by hand) and CRY-NEW-370 (the audit):
  the storeys as columns with each thing once at its first storey, every number marked as born or returning and
  checked against `first_numbers`, the holon's numbers gathered at E8 and the logarithms at E9, no unit anywhere,
  and the audit's no-anchor numbers kept off and counted by row.

## What was tested, and the predictions (written before the first run of the tests)
- Every number the sheet shows can stand at or above the storey where `first_numbers` says it is built: yes, once
  the holon's fractions sit at E8 and the logarithms at E9 (predicted: no failures).
- A number shown new twice on the sheet: none (predicted none, by construction of the marks; the test checks the
  hand marking).
- The holon's rows at E8 equal the values over the 240 roots: predicted yes for E, p, u, N, alpha omega (existing
  tests), and for the shares alpha, omega and the ruler psi = 2 omega (no existing test asserted those sets).
- One A3 page at footnotesize: predicted it would not fit unscaled (about 45 rows).

## Results
- All ten tests pass (`python -m physics.tests.test_machine_sheet`, about 6 s, most of it tectonic); `test_sides`
  passes; `test_config`'s scan for put-ins and typed constants passes over the new module.
- The predictions held, with two slips on the way (below). The page did not fit unscaled: rows were merged (roots
  and |W| in one row; the fraction and sqrt-3 of E3 in one entry; the laws in shared rows by theme) and the table is
  scaled to the page by `adjustbox`; it is one page (tectonic's log: "1 page").
- Entries: 99. Per storey: E0 4, E1 5, E2 4, E3 5, E4 6, E5 4, E6 4, E7 4, E8 22, E9 18, E10 4, E11 2, E12 8,
  E13 2, E14 2, E15 2, E16 3. Per group: the storey 47, the numbers born 12, the counts 8, the shares and
  couplings 14, the laws in counts 18. Marks: 91 numbers born, 56 returns.
- The numbers born, by storey: 0 and 1 at E0; -1 and 2 at E1 (the first opposite, s = -1); 4 at E2; 3, 6, 8, 12,
  1/2 and sqrt-3 at E3; 5, 10, 20, 120, phi and sqrt5 at E4; 40, 1920, i, sqrt2, sqrt3, sqrt6, sqrt10, sqrt15 at E5;
  72, 51840 and (sqrt2 + sqrt6)/2 at E6; 18, 126, 2903040 and 2 cos(pi/9) at E7; at E8 the counts 30, 240,
  696729600, 256, 14, 15, 19 and the holon's fractions (u: 1/19, 1/5, 1/3; N: 3/2, 2/3, 10/9, 9/10; alpha, omega:
  2/5, 3/5, 9/19, 10/19; psi: 4/5, 6/5, 18/19, 20/19, 4/3; alpha omega: 1/4, 6/25, 90/361, 2/9; the couplings 1/120,
  1/30, 1/10, 3/8) and the masses 10 sqrt2, 6 sqrt6, 6 sqrt10; at E9 pi/2, ln 2, e, ln(3/2), ln(10/9), 1/128, 15/64,
  2^-127 (put in), 16 pi; from E10 the stretch lambda_n and the dets -2 (as a norm at E10), -3 .. -7; at E12 3 sqrt5
  and -9/8; at E16 the 7 turns.

## Choices
- Marks: `\born{x}` (blue) where a number is shown first, `\again{x}` (black) where it returns higher up. "No number
  appears twice" is tested as: each number is born once on the whole sheet, and every return stands at or above its
  birth. Formula digits (exponents, Phi_d indices, (n - 1, 1), the digits of lambda_n) are not marked and not counted.
- Births come from `first_numbers`: 0 and 1 at E0, other whole numbers at E1, fractions at `series.first_fraction()`
  (E3), an algebraic number at the first E_n whose clocks with the parts hold it (its conductor divides L(n)), pi,
  logarithms and e at E9, lambda_n at E_n. A number and its opposite are two numbers here (sign kept), unlike the
  audit, which counts them as one.
- With the parts, (sqrt2 + sqrt6)/2 = 2 cos(pi/12) is built at E5, though it is E6's diagram eigenvalue; it stands
  at E6, which the rule allows. 2 cos(pi/30) of E8 is built at E5 with the parts, so E8's numbers-born cell says
  nothing new.
- The year: 120 stands at E4 (|W(A4)| = 5!); E8's positive roots and the frame's sum of delta_i^2 return it. The
  hour 10 at E4 (A4's positive roots). The day 30 at E8 (E8's one clock).
- The fine-structure coupling stands twice as two things: the holon's count 1/beth = 1/120 at u = 0 (E8) and the
  projection's law (1 - u^2)/beth with 1/128 at the hinge u = -1/4 (E9), the hinge not being a holon value.
- The group-1 numbers are typed and checked against `series` (det_exact, storey_roots, group_order, coxeter_order,
  stretch_exact); the clocks Phi_d and the digits of lambda_n are computed from `series` when the sheet is drawn.
- A new pointer: the shares alpha, omega and the ruler psi at E8 point at
  `test_machine_sheet.py::test_the_holon_shares_on_the_sheet_are_its_roots_values`, which compares every E8 share
  row with the values over the 240 roots (`machine.reflect.sides`).
- E12 is "space-time: the screen", E9 "the modem: the projection"; the other names are `labels.STOREYS`.

## Left off, and why
- The audit's no-anchor numbers (`unskew.audit().no_anchor`): 100 in 21 rows, counted by row in the footer: tick 8,
  day 5, year 1, speed 5, clock N 3, mass 4 alpha omega 2, ruler 5, chronon 11, charge alpha_em 4, light 5,
  distance 2, velocity 8, energy 5, momentum 1, mass 10, area 6, information 1, entropy 4, light c 5, charge alpha 4,
  mixing 5. Of these values 61 stand on this sheet once, at the storey that first builds them (mostly the holon's at
  E8). Truly absent: the wave speeds 1/sqrt(n - 8) and the sphere areas above E9, the masses 42 and 56, the count
  70, the side 9, 360/361 (the sheet shows alpha omega = 90/361 instead of 4 alpha omega), alpha at E4 and E5 (1/125,
  3/361, 1/135) and the weak angles of the sub-storeys (3/20, 9/34, 9/40, 3/10, 27/92).
- Built by no storey up to E16: 1/sqrt7 at E15 in three rows (light, velocity, c).
- No test behind them, only a function (`machine_sheet.NO_TEST`, 4): Koide's sqrt(m_k) at delta = 2/9 (E9,
  `modem.projection.koide_sqrt_masses`), the charge image on the four links (E12, `modem.screen.charge_image`), the
  tick onto a link (E12, `modem.links.link`), the phase bits of a fibre (E12, `thermo.information.phase_bits`).
- Not drawn: the views (Einstein, Newton, quantum, statistical) and the measured constants; they belong to the other
  two sheets.

## Slips
- `birth` first read 2 cos(pi/9) as transcendental (pi in it); a cosine of a rational turn is now taken out before
  pi is looked for.
- The number key first rounded to twelve places, so 2^-127 collided with 0; fractions are now keyed exactly.
- The PDF's page objects are compressed, so the one-page check reads tectonic's log ("1 page") instead.

## Limits
- The sheet is scaled to the page (about 0.8 of footnotesize): readable on A3, small on screen.
- The holon's pair laws (two holons' clock, a push, a pair's mass) stand at E8 as laws; the projection's and the
  screen's laws are a selection of what the package tests, not all of them.
- The birth of a number with a cubic or higher field is read from the clocks of its cosines and its square roots;
  numbers of other forms on the sheet would need `conductor` extended.
- `tests/test_machine_sheet.py` is not yet registered in `tests/run_all.py` (another agent holds that file).
