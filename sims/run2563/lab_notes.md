# Run 2563: the machine sheet, concepts at their birth storeys

The answer to the review of run 2559's machine sheet (record CRY-NEW-374). Four points: the core storeys E0..E9 on one
page and E10..E16 as the extended storeys on a second; only three storey names (chronon E1, holon E8, the modem E9);
rows as concepts in the order they are built, each at its birth storey as a formula, instead of values sorted by where
they are counted (which crammed everything into E8); and rule 10 of the procedure: a number only as the output of a
tested law, no lists of values.

Module `physics/machine_sheet.py`; tool `tools/machine_sheet.py` (writes `sheets/machine.tex`, compiles
`sheets/machine.pdf`); tests `tests/test_machine_sheet.py` (12 tests).

## Searched first
- `registry.py find machine sheet`: the sheets' records CRY-NEW-251 (concepts by layers), CRY-NEW-365 (time as the
  fourth link), CRY-NEW-370 (the audit of the big sheet), CRY-NEW-372 (the views sheet), CRY-NEW-374 (run 2559, the
  machine sheet as it stood); the rest are old-map records that share the words only. `seen.py machine sheet`: the
  same five lines in the map. `registry.py find concept birth`: CRY-NEW-370 and old-map records on other subjects.
- New here relative to CRY-NEW-374: the rows are concepts with a birth storey each (`CONCEPTS`), tested against the
  storeys themselves (series, first_numbers, the tick); the sheet is split into core and extended; the exploring
  names are gone; the numbers are a mark of their own (`\val`), each the output of the formula it stands in, once on
  the sheet, at most two an entry; lists of values are tested out.

## What was tested, and the predictions (before the tests were run against the new module)
- The changed tests, run against run 2559's module first: 11 of 12 red (only the births of single numbers, which did
  not change, passed). Predicted: all but that one red. Held.
- Each concept's first entry stands at the birth the storeys give: the one at E0 (det = |W| = 1, no root); the pair
  and what the shares make (u = omega - alpha, N = alpha/omega, psi = 2 omega, 4 alpha omega = 1 - u^2), the turn,
  the clocks and the roots at E1, the first storey with a root; phi at E4 (first_numbers); the hour and the year at
  E4, where |W| first is the year; the day at E8, where the Coxeter order first is the day, and with it the bits,
  charge, the couplings, two holons and gravity; space-time at E10, where the form first has a time. Predicted: all
  placeable so, with the shares' formulas at E1 and the holon's part only the sides E_e, E_o of a day. Held.
- Predicted about 60 entries; the test caps them at 60. Result 58.

## Results
- All 12 tests pass (about 3 s, most of it tectonic); `test_config`'s scan for put-ins and typed constants passes over
  the module. `test_sides` fails on `particles/pdg_views.py`, a new file of another agent, not on this module (its
  imports did not move).
- Two pages (tectonic: 2 pages): the core on the first, the extended storeys on the second; nothing collides at
  60 dpi or 150 dpi.
- The concept rows, birth storey first, then where they change:

  | concept | born | changes at |
  |---|---|---|
  | the one: det = \|W\| = aleph = 1 | E0 | |
  | the pair: chi = +-a, alpha + omega = 1 | E1 | E8 (alpha = E_o/B, omega = E_e/B) |
  | the turn: s_a^2 = 1 | E1 | E2 (s_a s_b)^2 = 1, E3 (s_a s_b)^3 = 1 and cos 2pi/3 = -1/2, E9 \|W\| infinite |
  | the clocks: det(x - w) = Phi_2 | E1 | E3 Phi_2 Phi_3 and the law (x - 1)P_n = x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1, E4 Phi_5, E9 the shear and the waves, E10..E16 the stretch lambda_n |
  | the roots and the form: (a, a) = det = 2 | E1 | E3 det = 9 - n, E8 \|Phi\| = 240 one orbit, E9 delta^2 = 0, E10 (2 delta + a_10)^2 = -2 |
  | speed u = omega - alpha | E1 | E8 u = p/E, E9 u = sin theta = tanh y, E12 \|u\| = 1 one link a step |
  | clock N = alpha/omega | E1 | E8 E_o/E_e, E9 e^(-2y) and 1/T = ln N |
  | ruler psi = 2 omega | E1 | E9 light at N/psi^2 |
  | mass 4 alpha omega = 1 - u^2 | E1 | E8 m^2 = 4 E_e E_o (alpha omega = 2/9 at u = 1/3), E9 Koide's Q = 2/3, E12 two lights back to back |
  | phi = 2 cos pi/5 | E4 | E5 i and sqrt2 from clock 8, E7 the first cubic |
  | the hour gimel = \|Phi+(A4)\| = 10, the year beth = \|W(A4)\| = 120 | E4 | E8 beth = 4 daleth, E9 the frame of four days |
  | the day daleth = h(E8) = 30 | E8 | E9 E_k = m daleth/k, E12 the walk's unit 3 sqrt5/m |
  | the bits: a chronon from eight ticks | E8 | E9 S = A/4 |
  | charge: Tr T3^2/Tr Q^2 = 3/8 | E8 | E9 sin^2 theta_W = 15/64 at the hinge |
  | couplings: 1/beth, 1/daleth, 1/gimel | E8 | E9 alpha_em = (1 - u^2)/beth = 1/128 at u = -1/4; alpha_G put in |
  | two holons: one clock, a push, a pair | E8 | |
  | gravity: its charge is E, rank two | E8 | E9 Schwarzschild, E12 every pair attracts (-9/8) |
  | space-time: (n - 9, 1) beside E8 | E10 | E12 (3, 1) and the lens, E16 seven turns |

- Entries: 58 (run 2559: 99). Per storey: E0 1, E1 8, E2 1, E3 3, E4 3, E5 1, E6 0, E7 1, E8 12, E9 13; extended
  E10 3, E11 1, E12 6, E13 1, E14 1, E15 1, E16 2. Numbers shown: 30, each once (run 2559: 91 births and 56 returns).
- E6 holds nothing new on these rows; its column is drawn narrow.

## Choices
- One mark, `\val{x}`, for a number; the blue/black pair of born and again is gone, since each number is shown once.
  The test reads it with first_numbers as before (a number at or above the storey that first builds it).
- "A formula" in the tests: a piece of mathematics holding a relation (=, |, <, >, an arrow). Outside formulas an entry
  may hold at most two numerals (so "(3, 1)" passes, a bare "Phi_2 Phi_3 Phi_5" would not); a storey's name E_n is a
  name, not a numeral. A list is three or more numbers separated by commas, anywhere.
- An entry may point at several tests (pointers are a tuple); every pointer must name a test function that exists.
- The shares' formulas stand at E1 (the pair makes two sides; test_series_overview's shares test derives u, N, psi
  and 4 alpha omega from alpha + omega = 1 alone); E8 only turns them into the day's sides. Fractions are first built
  at E3, so no value of the shares is shown at E1.
- Rows are ordered by birth storey; inside one storey the order of the review (the pair, the turn, the clocks, the
  roots; then what the shares make).
- The rapidity is written y on the sheet (as the lens's depth at E12), so that phi is only 2 cos pi/5.
- The waves of the modem (steady and three carriers, E = b_1 + 15 b_2 + 10 b_3 + 6 b_5) stand in the clocks row at E9:
  they are the shear's clocks taken apart.
- The extended page shows every storey's stretch lambda_n: it is what changes at each of them.
- The footer is short: what kinds of values stay off, the audit's 100 unanchored numbers (by total only), 1/sqrt7 built
  by no storey, the four entries with only a function behind them, and the dagger for the put-in alpha_G.

## Dropped relative to run 2559
- The block of the numbers born (0, 1, -1, 2, 3, ..., sqrt15, the surds of E6, the transcendentals listed).
- The holon's value lists: E and p over the roots, u, N, alpha, omega, psi and alpha omega as lists of fractions, the
  masses 10 sqrt2, 6 sqrt6, 6 sqrt10 and the whole masses; the logarithms ln 3/2, ln 10/9.
- The root counts and group orders storey by storey (2, 4, 8, 20, ...; 12, 120, 1920, 51840, ...), the Coxeter numbers
  of E5, E6, E7, the dets of E11..E16 one by one (the law det = 9 - n stands once at E3).
- The universe's count N alpha_G^2 = 16 beth = 1920 (put in) and alpha_G's value 2^-127 (the law stands, marked put
  in); light's circle at 3M and the last stable orbit at 6M; the line "nothing new at E8" of the numbers.
- The names latch, triangle, hub, four, sixteen, families, web, screen, and "the One" as a storey name.
- The test of the holon's share rows against the 240 roots (those rows are gone; the shares test of the suite holds
  the law alpha = E_o/B, omega = E_e/B over the roots).

## Slips
- The first footer named "the numbers born" of run 2559 and failed the test that the block is gone; reworded.
- The loose-numeral count first read the storey name E_8 as a numeral; storey names are now taken out before counting.
- A retired name came back through a footer label ("the four links"); now "four links".

## Limits
- The extended page is sparse: seven columns, seven rows, most cells empty; it is laid out at the core's size, not
  enlarged.
- What counts as a formula is read from the LaTeX (a relation in the math); a number written in words is not counted.
- `tests/test_machine_sheet.py` is registered in `tests/run_all.py` already (from run 2559); no change there.
