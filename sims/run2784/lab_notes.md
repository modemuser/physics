# Run 2784: the one 2

The owner, 17 Dec: "Have we mapped the unwanted 2 as an ansatz? Because I feel there's something to this. It's the only
2. It's weird. ... Or did it just dissolve in the modem?"

Question: does every stray 2 come from one source, <theta, theta> = 2, and does it dissolve in the modem?
Budget: 2 hours, one round.

## Searched first (twice, different words)

`scripts/registry.py find`:
- "unwanted two": 0 records.
- "size two": 18, among them CRY-NEW-556 (run 2768, h = g/2), CRY-NEW-555 (run 2767), CRY-1558 (|g| = 2 iff w^t alpha
  = +-theta), CRY-1651 (Lean: tau^2 = -3 on the 60), CRY-1587.
- "half norm": 0; "half-norm": CRY-NEW-558, CRY-NEW-556, CRY-1085.
- "determinant two": 0; "det 2": CRY-NEW-351, CRY-1524, CRY-684, CRY-534, CRY-407, CRY-321, CRY-299 (other dets).
- "factor two": CRY-NEW-89 (failed), CRY-839..846, BOT-127, BOT-139, BOD-059 (old map, not on this question).
- "smarr": CRY-NEW-362 and old-map parked records.
- "theta,theta": CRY-1085, CRY-1063.
`scripts/seen.py`: "unwanted two" 0, "theta theta two" 0, "half norm" 1 (run 2768's own notes).

Read: CRY-NEW-561 (run 2777), CRY-NEW-557 (run 2769), CRY-NEW-556 (run 2768), CRY-NEW-558 (run 2770); code
size_two.py, bit_readings.py, cube.py, tree.py, mass_scale.py, config's bit_reading; tests test_tick_and_bit.py
(sections 4, 6, 7: three expected failures already say "only the same number" for lambda_C r_s, the 4 of a bit of
horizon, and the 2 left over vs the size-two bit), test_cube.py (Smarr's 1/2).

Slip in the brief: CRY-365 is not "D4 determinant 2, Gram determinant 4" (it is a ShortLex entropy record). The
determinant 2 with Gram determinant 4 is CRY-NEW-557's (run 2769): the four constants keep det -2, Gram det 4, span
D3 + Z in place of the SI frame's D4.

What the coordinator found, verified:
- the 2 is not in the ledger as an ansatz: confirmed (no Setting names it; grep of config.py).
- it is in the ledger only through `bit_reading` (kind interpretation; to_find "whole ... or the reader's half-norm
  <theta, theta>/2"): confirmed.
- the other 2s come out of computations (cube's det, G at tick^2, lambda_C r_s, Smarr, 4 ln 2, size-two bit) or out
  of borrowed textbook coefficients (cube.LAWS, `textbook_law_groups`): confirmed; none is a Setting.
- the cosine reading is not taken: confirmed (value "whole").

## The plan, and predictions BEFORE computing

New module physics/modem/twos.py (names checked free), tests tests/modem/test_twos.py; cube.py gets the constants in
d space directions (Newton's G in d directions: F = G m1 m2 / r^(d-1), so [G] = M^-1 L^d T^-2).

Test of one source: scale E8's form so <theta, theta> = N (<x, y>_N = (N/2) <x, y>). The tick (its Cartan integers)
does not see N. A 2 that moves with N is <theta, theta>. A second probe: the number of space directions d (3 observed,
d = n - 9 at n = 12). A 2 that moves with d is the horizon's dimension d - 1.

Predictions:
P1 raw size-two bit max |<w^t alpha, theta>_N| = N (moves); the reflection's integer 2<x, theta>_N/<theta, theta>_N
   keeps 2 for every N (the Cartan diagonal <theta, theta^vee> = 2); the cosine <x, theta>_N/<theta, theta>_N keeps 1.
   So both of the package's readings are free of N; only the raw product moves. The 2 between whole and cosine is the
   reflection's 2, s(x) = x - 2 (<x, a>/<a, a>) a, which N = 2 makes equal to <theta, theta>.
P2 the cosine reading is the spin projection under theta's su(2): for every root, the theta-string has spin j = |h|,
   h = g/2 in {0, +-1/2, +-1}; the whole bit is the su(2) weight 2m. Spin 1/2 is the Cartan 2.
P3 |det(c, hbar, G_d)| = d - 1; G's tick exponent d - 1; Gram det (d - 1)^2; Smarr T S / M = (d - 2)/(d - 1)
   (= 1/2 at d = 3, equal to the textbook coefficients' product); the mass scale's /2 (m/m_P = alpha_G^(1/2)) is
   1/(d - 1). These 2s move with d, not with N.
P4 the five targets (lambda_C r_s = 2 l_P^2, S = A/(4 l_P^2), T_H via Smarr, Landauer, m_p = m_P sqrt(alpha_G)) stay
   green under 'whole' and 'cosine': none of them reads the bit's unit.
P5 the 2s split into at least four sources: the Cartan (polarization) 2 (<theta, theta> at N = 2; size-two bit,
   mirror level, half-norm One, spin 1/2), the horizon's dimension d - 1 (cube, G, Smarr, mass scale), the full turn
   (2 pi), the count of two (two shares alpha + omega = 1: u = 2 omega - 1, the bit's two values: ln 2). Schwarzschild's
   2 (lambda_C r_s, the 4 of S = A/4) is a borrowed coefficient that reads neither N nor the bit. No single reading
   collapses them: the owner's "one 2" is not reached; it stays an expected failure.
P6 "did it dissolve in the modem?": the modem's own 2s are <theta, theta>; the cosine reading absorbs them (size-two
   bit -> 1, the One per tick); the whole reading passes the 2 to the stack (n jumps by 2 at the size-two tick). The
   observer's 2s never pass through the bit: they did not dissolve, they were never in the modem.

## Red first

tests/modem/test_twos.py written before physics/modem/twos.py: 13 FAIL (no module), the five textbook forms ok (they
are green with their sources as now, as the brief expected), 5 expected failures (then on ImportError; after the
module, each fails on its assertion).

## Results (computed exactly; tests/modem/test_twos.py: 18 ok, 5 expected failures, 4.5 s)

The census (value at N = 2, d = 3; moves with the root norm N? with the space directions d?):

| the 2                                   | value | N | d | source                      | traced by |
|-----------------------------------------|-------|---|---|-----------------------------|-----------|
| size-two bit, raw <w^t a, theta>        | 2     | y | n | <theta, theta>              | test_the_raw_size_two_bit_is_theta_theta |
| the half-norm One <a, a>/2              | 2     | y | n | <theta, theta>              | test_the_one_is_the_norm_in_thetas_unit |
| the mirror level n + <a, theta>/2       | 2     | y | n | <theta, theta>              | test_where_the_modem_absorbs_the_two |
| the stack's jump at the size-two tick   | 2     | n | n | the reflection's 2          | test_the_stacks_jump_keeps_its_two_for_every_norm |
| the size-two step as the places read it | 2     | n | n | the reflection's 2          | test_where_the_modem_absorbs_the_two |
| whole over cosine                       | 2     | n | n | the reflection's 2          | test_the_cosine_reading_is_spin_under_thetas_su2 |
| spin 1/2 under theta's su(2)            | 2     | n | n | the reflection's 2          | same |
| det(c, hbar, G)                         | 2     | n | y | d - 1                       | test_the_cubes_two_is_the_horizons_dimension |
| G's tick exponent                       | 2     | n | y | d - 1                       | same |
| Gram determinant of hbar and G          | 4     | n | y | d - 1 (squared)             | same |
| Smarr's 1/2                             | 2     | n | y | d - 1                       | test_smarrs_half_is_the_horizons_dimension |
| the mass scale's 1/2 (127/2)            | 2     | n | y | d - 1                       | test_the_mass_scales_half_is_the_horizons_dimension |
| lambda_C r_s = 2 l_P^2                  | 2     | n | n | a borrowed coefficient      | test_the_borrowed_coefficients_do_not_read_the_bit |
| S = A/(4 l_P^2)                         | 4     | n | n | a borrowed coefficient (sq.)| same |
| Heisenberg's 1/2                        | 2     | n | n | a borrowed coefficient      | same |
| equipartition's 1/2                     | 2     | n | n | a borrowed coefficient      | same |
| hbar = h/(2 pi)                         | 2     | n | n | the full turn               | test_the_two_of_hbar_is_the_full_turn |
| Landauer's ln 2                         | 2     | n | n | the count of two            | test_the_two_of_u_is_the_two_shares |
| u = 2 omega - 1                         | 2     | n | n | the count of two            | same |
| two carriers of the size-two bit a tick | 2     | n | n | the count of two            | test_the_raw_size_two_bit_is_theta_theta |

Predictions:
- P1 held: raw size-two bit = N for N in 1, 2, 3, 4, 6; the weight keeps 2, the cosine 1; the Cartan integers and
  the reflections do not see N.
- P2 held: j(theta-string) = |h| on all 240 roots; 112 at 1/2, 2 at 1 (+-theta), 126 at 0.
  So   whole bit g = <x, theta^vee> = 2m,   cosine h = m,   the 2 = <theta, theta^vee> = 2 (the Cartan diagonal).
- P3 held: det(c, hbar, G_d) = 1 - d, G at tick^(d - 1), Gram det (d - 1)^2, T S/M = (d - 2)/(d - 1) (= 1/2 at d = 3,
  equal to cube.product's textbook 1/2), m/m_P = alpha_G^(1/(d - 1)) (127/2 = 127/(d - 1)).
- P4 held: the five forms green under whole and cosine (CODATA pins).
- P5 held, with one correction: five families (the reflection's 2 counted with <theta, theta>).
- P6 corrected: I predicted the cosine absorbs the modem's 2. It does so at the places only (the size-two step reads
  h = 1, tau^2 = 0). The stack (modem.stack.levels) does not read the setting: s_0 adds <alpha, theta> to n, so n
  jumps by 2 at the size-two tick under every reading. Under whole, cosine and sign all five families stay.

Answer to the owner: the 2 has not dissolved in the modem, and it is not one 2. The modem's own 2s are all one source,
<theta, theta> = 2, which written free of the norm is the reflection's 2 (the Cartan diagonal, spin's 1/2): the
whole bit is twice the spin of theta's su(2). The 2s of the laws come from elsewhere: d - 1 (the horizon's dimension:
cube, G, Smarr, the mass scale), Schwarzschild's coefficient (borrowed), the full turn, the count of two. They never
pass through the bit, so no reading of the bit can absorb them.

Ledger: no new ansatz. The one chosen step that carries the 2, the bit's unit, is already the setting bit_reading
(interpretation); its to_find now names the 2 as the Cartan diagonal. The forced part is recorded as a found law,
law_the_bit_is_twice_spin (found_by test_the_cosine_reading_is_spin_under_thetas_su2). Schwarzschild's, Heisenberg's
and equipartition's coefficients are already borrowed (cube.LAWS, textbook_law_groups). d = 3 is an observation
(a target), not a put-in.

## Slips

- The brief cites CRY-365 for "D4 determinant 2, Gram determinant 4"; CRY-365 is a ShortLex entropy record. The
  determinant 2 / Gram 4 is CRY-NEW-557's.
- The brief's two N conventions disagree ("readings g/N" and "the cosine family g (2/N)"). I used the form scaled to
  <theta, theta> = N, under which both of the package's readings are N-free; only the raw product moves.
- Order: the cube's d-functions were printed once at the console before tests/modem/test_twos.py existed (a probe of
  the arithmetic, not of a target); the tests were then written first for everything in modem/twos.py.
- First draft of test_where_the_modem_absorbs_the_two asserted the mirror level reaches a step of 1 on the first
  size-two root; it moves by 1/2 at most there. Corrected to "in halves, never more than one".

## Limits

- "The two lights of a meeting" is a count of two in config's meeting text (modem.screen.photon, the found meetings);
  not probed by N here (it reads the roots, not the form's scale).
- Schwarzschild's 2 is traced only to the textbook coefficient (escape: v^2/2 = G M/r). That it is the polarization 2
  of a quadratic form, the same kind as <theta, theta> = 2 q(theta), is a lead: the kinetic form is not E8's form in
  code. Its d-dependence is convention-bound (Tangherlini's 16 pi G/((d - 1) Omega_(d-1)) vs Newton's 2) and was not
  used as a probe.
- Guard test_numbers is red on the base for modem/screen/quasicrystal.py (1 -> 2 bare numbers, lines 126, 164), a file
  this run did not touch; twos.py itself passes.
