# Run 2778: the tree of the tick and the bit, and the mass scale

Branch run/2778 from run/2777 (d346bf77), cloud (6b90bc77, line/14) merged in. Budget 90 min, one round.

Merge: no textual conflict. Run 2771 moved the tick's readings out of machine/tick.py, so run 2777's test called
`tick.counts` / `tick.bits`, which no longer exist: four of its expected failures were failing on AttributeError, not
on their targets. Fixed to `physics.modem.readout` (bits, counts); every xfail then checked to fail by AssertionError.

## Searched first

- `registry.py find`: "gravity halvings", "proton Planck mass", "alpha_G 2^-127": no record. "hierarchy": 69 records,
  all on the family hierarchy (CRY-NEW-72 to CRY-NEW-425: lens, tilt, rolling triangle), none on the Planck-to-proton
  scale.
- `seen.py`: "gravity_halvings": runs 2534, 2565, 2760 (the put-in, now an ansatz); "2^-127": CRY-NEW-346, -347 (run
  2530, alpha_G = 2^-127 at the hinge, a count match on CODATA), CRY-NEW-552, run 2766 (the power-of-two uniqueness:
  120/(1 - u^2) = 2^k has u = +-1/4, k = 7 and u = +-7/8, k = 9 only); "alpha_G": CRY-NEW-554 (run 2763, S = 2/3 is the
  proton's screening), run 2760 (the proton's read alpha_G within 0.38 sigma of G).
- Package: config `gravity_halvings` = 120, kind **ansatz** (since 16 Dec; to_find: "a mechanism from the stack, one
  halving a tick of the year"); `gravity_full_turn` (ansatz, the screening's full turn); `tick_laws.gravitational_coupling`
  (2^-127 at u = -1/4), `screening.gravitational_coupling_read_by_the_proton` (2^-127 x 1.0048879, run 2760). The package's
  m_p/m_e: config `mass_ratio_mp_me` says the bare holon gives 1 (mirror roots of equal weight, CRY-NEW-178);
  `modem.demodulation.numbers.proton_electron_ratio` gives 6 pi^5 = 1836.118, "a count match, not derived" (CRY-NEW-171
  withdrew it from the list). No other m_p/m_e in the package.
- Run 2777 (CRY-NEW-561): the tick-and-bit table, the hand flip m = (pi/2) flips a tick, the masses as expected failures.

New here: the quantities as a tree grown from the tick (generations); the one-unit line and which picture the package
forces; the mass scale read as the halvings (m_p/m_P = sqrt(alpha_G)), the flip rate per tick as 2^-n, and run 2777's
mass and Compton targets rewritten through it.

## Predictions (by hand, before computing)

Part A, the tree (root the tick (1, 0); generation 1 the bit (0, 1); generation n every product and quotient of two
nodes of earlier generations):
A1. Generation 2: tick^2 (area), bit^2, tick bit (inverse temperature), tick/bit, bit/tick (entropy rate), tick^0 (pure
    number). Generation 3: tick^-1 (energy, mass, momentum, frequency), tick^-1 bit^-1 (temperature), tick^-2 (force,
    curvature), tick^3 (volume), bit^-1, tick^-3 bit (entropy flux). Generation 4: tick^-4 (energy density, Hawking's
    luminosity). Every quantity and every law (in bits) by generation 4. The tree grows lopsided: it starts from the
    tick, so positive tick powers come a generation before their inverses.
A2. bit^2 is made at generation 2 (bit times bit): the rule does not forbid it; no quantity and no law sits there.
    With k_B kept as a unit, Stefan-Boltzmann's group k_B^4 sits at bit^4 (its T^4 carries bit^-4 back).
A3. Against history (a guide): time and length together at 0 (c a count), area 2, energy and mass 3, temperature 3;
    entropy at 1, historically late (1865): history's order is not the tree's.
A4. With k_B a count the tree is the line tick^a; the bit is tick/tick (tick^0), the first branch, and energy is
    bit/tick at generation 2, one generation before the two-axis tree has it. The package forces the line: its bits
    are counts of ticks (readout.counts: E + Q = 30, omega = Q/30 a pure fraction) and c, hbar, k_B span the kernel
    with index 1.

Part B, the mass scale:
B1. Bare: m_p = m_P 2^-63.5 is 0.244 per cent low (half of alpha_G's 0.488). Read by the proton (run 2760):
    m_p/CODATA = sqrt(read/measured alpha_G), the G cancels, about 1 + 4e-6: within G's uncertainty, outside 1e-6.
    This is alpha_G = (m_p/m_P)^2 restated, not a new reach: the hierarchy m_p/m_P is the halvings ansatz.
B2. m_e = m_p/(6 pi^5): about 1.9e-5 heavy plus m_p's 4e-6, so outside 1e-6 and near G's 2.2e-5. With the bare
    holon's ratio 1 it misses by 1836.
B3. nu_p = (2/pi) 2^-63.5 = 2^-64.15: not a whole power; the halvings give 2^-127/2 = 2^-(120 + 7)/2, the year plus
    log2 of 1/alpha_em = 128. nu_e from CODATA about 2^-75 (estimate): a count to look at, not derived.
B4. Run 2777's m_p and the two Compton targets through the halvings stay expected failures at 1e-6 (G-limited);
    m_p reaches the target at G's uncertainty. m_e stays an expected failure unless 6 pi^5 is within the tolerance.

## Tested

Tests written first and seen red (every new test FAIL on the missing modules, the expected failures already failing):
`src/python/physics/tests/math/test_tree.py` (LEVEL 1, 7 tests), `src/python/physics/tests/modem/modulation/test_mass_scale.py`
(LEVEL 1, 7 tests); run 2777's four mass and Compton targets in `tests/math/test_tick_and_bit.py` rewritten to read the
flips per tick through the halvings (the ratio target kept on the day's counts). Then the code:
`physics/math/tree.py` (tick_and_bit_tree, tick_tree, first_generation_of_quantities, first_generation_of_laws,
on_the_line, by_generation) and `physics/modem/modulation/mass_scale.py` (body_over_planck, flips_per_tick,
flip_exponent, halvings_exponent; the last marked "ansatz: gravity_halvings" and added to that Setting's used_by, the
new green proton test to its reaches). Every expected failure checked to fail by AssertionError (identity decorator).

## Results

8 green, 6 expected failures in the two new modules (tree 6 and 1, mass scale 2 and 5); run 2777's module 10 green,
10 expected failures (unchanged, four bodies rewritten).

### Part A: the tree, by generation (cells tick^a bit^k; parents as first made, named ones preferred)

    gen 0   tick              time, length
    gen 1   bit               entropy, heat capacity
    gen 2   bit/tick          entropy rate                                  (0,1)/(1,0)
            tick/tick         pure number, action, velocity                 (1,0)/(1,0)
                              laws in bits with hbar or k_B only: Compton, de Broglie, Heisenberg, Dirac,
                              Schroedinger, Coulomb, Ampere, von Klitzing, ideal gas, Fermi, Boltzmann factor,
                              equipartition, Unruh, Wien, Planck's law, Bekenstein bound, Stefan-Boltzmann,
                              thermal wavelength
            bit^2             (nothing)                                     (0,1)*(0,1)
            tick/bit          (nothing)                                     (1,0)/(0,1)
            tick bit          inverse temperature, entropy per energy       (1,0)*(0,1)
            tick^2            area, time squared; Newton, Schwarzschild, Einstein, Tolman, Bekenstein-Hawking,
                              COW, alpha_G, Planck length                   (1,0)*(1,0)
    gen 3   tick^-3 bit       entropy flux
            tick^-2           force, power, curvature, mass squared; Hawking temperature, Planck mass,
                              Chandrasekhar, Jeans
            tick^-1 bit^-1    temperature                                   (0,0)/(1,1)
            tick^-1           energy, mass, momentum, frequency, acceleration   (1,0)/(2,0)
            bit^-1            inverse entropy
            tick^3            volume
            tick^4            Hawking lifetime
    gen 4   tick^-4           energy density; Hawking luminosity
    cells made: 1, 1, 6, 24, 96 in generations 0 to 4; named: 1, 1, 4, 7, 1

A1 held, with one slip in my hand table (entropy per energy is tick bit, generation 2, not 3). Every quantity and every
law is in by generation 4; Hawking's luminosity alone needs 4.
A2 held: bit^2 is made at 2, bit^-2 at 3; the rule does not forbid them; nothing sits there. Reason: a bit counts by
adding (S = log2 W), so no law multiplies two bits. With k_B kept, Stefan-Boltzmann's k_B^4 sits at bit^4.
A3: history's order is not the tree's (expected failure): time = length at 0, energy = temperature at 3, entropy at 1.
A4 held: on the line (k_B a count) tick 0, tick/tick 1 (the bit's place), tick^-1 and tick^2 at 2. Energy is bit/tick
there, one generation earlier than in the two-axis tree, where bit/tick is an entropy rate. The package forces the
line: bits are counts of ticks (E + Q = 30 for all 240 roots), c, hbar, k_B span the kernel with index 1, and the walk
makes mass (pi/2) flips per tick.

### Part B: the mass scale

    alpha_G = G m_p^2/(hbar c) = (m_p/m_P)^2,   m_p/m_P = sqrt(alpha_G),   nu_p = (2/pi) sqrt(alpha_G)
    package: alpha_G = alpha_em(u) 2^-120, at u = -1/4: 2^-7 2^-120 = 2^-127,  sqrt = 2^-127/2 = 2^-63.5
    CODATA: m_p/m_P = 7.685e-20 = 2^-63.4965

- m_p = m_P 2^-63.5 (bare): 0.243 per cent low (expected failure). m_p = m_P sqrt(alpha_G read by the proton,
  2^-127 x 1.0048879): +4.30e-6, inside the 1.12e-5 a mass carries from G: GREEN. At 1e-6 (run 2777's target) it stays
  an expected failure; no mass in kilograms from the tick can beat G's uncertainty. [B1 held]
- m_e = m_p/6 pi^5: +2.31e-5 (6 pi^5 is 1.88e-5 low, m_p 4.3e-6 high), 2.1 times G's share: expected failure.
  m_e with the bare holon's ratio 1: 1836 times. [B2 held]
- n_p = 127/2 exactly from the counts (120 the year ℶ, 7 = log2 128 = log2 of 1/alpha_em at the hinge): green.
  nu_p = (2/pi) 2^-63.5 = 2^-64.1515: not a count (log2(pi/2) = 0.6515 from the walk's quarter turn): expected failure.
  CODATA's m_e: nu_e = 2.6645e-23 = 2^-74.990, 0.66 per cent from 2^-75: expected failure, a count seen. [B3 held]
- Run 2777's targets through the halvings: m_p 4.3e-6, m_e 2.31e-5, lambda_p 4.3e-6, lambda_e 2.31e-5 off: all four
  stay expected failures at 1e-6, from 19 to 22 orders down to 10^-5. [B4 held]

Is the mass scale the halvings? Yes, and nothing more: m_p/m_P = sqrt(alpha_G) is alpha_G's definition read with the
tick at Planck's time, so the hierarchy 10^-19.1 is the one ansatz gravity_halvings (with the reading point's 7). It
explains run 2777's 10^22: the day's counts give a chronon's rate (order one flip a tick); the body's rate is
2^-63.5 of that for the proton. What is not here is m_p/m_e: the electron needs it, and the package has it only as
6 pi^5, a count match.

What is put in: gravity_halvings = 120 (ansatz), gravity_full_turn (ansatz, for the read alpha_G), reading_share
(ansatz, u = -1/4 and so the 7); the screening reads measured masses (e, mu, tau, t, p, n, W, Z) in its logarithms, so
the read m_p carries CODATA's m_p logarithmically; 6 pi^5 (a count match, numbers.proton_electron_ratio).

### A paragraph for a page

We start from one tick. It makes a bit; then every product and quotient of what is already there makes the next
generation. Time and length are the tick itself; the bit is entropy; at the second generation come area, the pure
numbers (where c and hbar sit as counts), and the bit per tick; at the third energy and mass, temperature, force and
curvature; at the fourth the energy density. Every quantity in the textbooks, and every law we test, is in the tree by
the fourth generation, and none sits where two bits multiply: bits add. Read with the bit itself a count, as the
machine counts it (a bit is a tick that carries one), the tree is a single line of powers of the tick, the bit its first
branch, and a mass is bits per tick. Which mass is fixed by gravity: the proton's rate is the chronon's halved 63 and a
half times, 2^-127/2, the year's 120 halvings and the 7 of 1/alpha = 128, halved by a square root.

## Slips

- The merge from cloud left run 2777's test calling machine.tick.counts and .bits (moved by run 2771 to
  modem.readout): four expected failures were failing on AttributeError. Fixed; an expected_failure that swallows
  AttributeError hides this kind of break.
- My hand table put entropy per energy at generation 3; it is tick bit, generation 2 (fixed in the test, the tree
  unchanged).
- A first draft of the ratio test text said nu_p = 2^-64.148 (CODATA's); the bare is 2^-64.1515.
- Run 2777 left two bare numbers (cube.MARGOLUS_LEVITIN_FACTOR, hand_flip's 16) that test_numbers caught on the merged
  line: marked and written as its law (two hands of eight).
- Guards were run eight at once in one batch (above the 3-core limit) before I caught it; later batches three at once.

## Limits

- The tree's rule (products and quotients of any two earlier nodes) is one choice; with tick times tick allowed at
  generation 1 area would come one generation earlier. Parents are not unique; generations are.
- Quantity names are the SI's, borrowed; the tree finds where they land, not why.
- m_p through the halvings is alpha_G restated, not a new reach: the green test adds kilograms, not physics.
- test_marks has one red not from this run: paper/article/B-not-reached.tex's "(by hand, and computed)" in the stack
  section (on cloud already).
- Not in Lean; no hostile read; no site work.
