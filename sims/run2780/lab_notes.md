# Run 2780: the odd reading, the electron at the other end of the proton's seesaw

Branch run/2780 from cloud (aebf03fc) with run/2779 (1f46de33) merged in (cloud did not hold it yet). Budget 90 min, one
round.

The owner, 17 Dec: "try the odd reading for the electron". Run 2779 (CRY-NEW-563) found every reading the package has
even under the seesaw's flip r -> -r (q^2, alpha(u) = (1 - u^2)/120, 4 E_e E_o, the swing, gravity's E(a) = E(-a)), so
the electron came out with the proton's mass. The 1836 needs a reading odd under the flip.

## Searched first

- `registry.py find`: "odd reading" (4 records, all on the tick's other side and orders: CRY-1003, CRY-968, CRY-967,
  CRY-961; none a mass reading), "shares swap" (0), "electron proton ratio" (0), "atanh electron" (0), "omega over alpha
  electron" (0), "day sum electron" (0), "1836" (29: CRY-NEW-563 run 2779, CRY-NEW-562 the mass scale, CRY-NEW-178 the
  mirror roots of equal weight, CRY-NEW-165 withdrawn ten-ball, CRY-NEW-163, -164, -171 the 6 pi^5 count match,
  CRY-NEW-23 single-k eigenvalue ratios miss), "muon electron ratio" (0), "lepton masses" (CRY-NEW-101 open: the muon
  and tau gaps 22.97 and 12.16 ticks of E12's stretch; the Koide records CRY-NEW-422 to -434).
- `seen.py`: "odd seesaw" (0), "shares swap" (2: run 1291's Doppler shares, and the Lean PairOfChi line "read along the
  other way, the shares swap", a change of sign of amount and direction; neither a mass), "N = alpha/omega electron" (0),
  "electron proton mass ratio" (1, run 2325, the Bohr radius scaling), "mercator electron" (0).
- Package: run 2779's `mass_scale` and `test_one_seesaw`; `alphabet.clock` (N = (1 - u)/(1 + u)), `psi`, `ruler`,
  `interval` (N psi^2 = 1 - u^2, the even one); `day_sums.day_sum` (f = <alpha, b>), `alternating_sum` (s2 = 30 T3);
  `stack.levels.level_after_a_day` (n -> n - f); `translation.hand_flip` (run 2777). The u table: run 2766's
  `test_only_two_rational_points_give_a_power_of_two_for_inverse_alpha_em` (u = -1/4 and -7/8, not only +-1/4) and
  `test_the_couplings_move_with_the_point` (135, 128, 125, 120 at -1/3, -1/4, -1/5, 0) are cited, not duplicated.

New here: an odd reading of each kind the brief names, built and tested against CODATA's m_p/m_e; the shares swap shown
to be the Mercator flip; the u table at u = +-1/2 and +-1 with each point as a target against PDG's 1/alpha(M_Z).

Slip before predicting: a probe printed the two ends' counts, day sums and sides before the predictions below were
written (proton root (1,2,2,3,3,3,2,1), Lbar: E = Q = 15, f = -3, s2 = 15, sides (6, 9); electron root its opposite, L:
E = Q = 15, f = +3, s2 = -15, sides (6, 9); the dictionary's e: E = 24, Q = 6, f = 6). P1 and P4 use them.

## Predictions (by hand, before the tests)

P1. (a) on the roots' own shares: the counts (E, Q) are even under r -> -r (g_t -> -g_t keeps which ticks carry a bit),
    and the proton's root has E = Q = 15: alpha = omega = 1/2, N = 1, psi = 1. The swap (alpha, omega) -> (omega, alpha)
    is the identity there; any reading in N or psi of the root's own shares gives m_p/m_e = 1.
P2. (a) at the reading point: the shares (5/8, 3/8) at u = -1/4 swapped are the shares at u = +1/4: the swap is u -> -u,
    phi -> -phi on the Mercator, N = e^(-2 phi). Every monomial alpha^a omega^b gives m_p/m_e = (5/3)^(a - b): N gives
    25/9 = 2.78, psi 3/5 (the proton lighter), the light speed N/psi^2 (5/3)^4 = 7.7. 1836 needs a - b = 14.71: no
    whole exponent. Expected failures.
P3. (b) linear in the sign: per carrying tick (Q = 15) a factor e^(-u): m_p/m_e = e^(2 Q |u|) = e^(15/2) = 1808.04,
    1.5 per cent low; per carrying tick e^(-phi) = sqrt N: (5/3)^15 = 2125.8, 15.8 per cent high. Neither lands.
    At the own swing |u| = 1/5: 3/2 per unit, 18.54 units needed.
P4. (c) the day sum is odd, f_p = -3, f_e = +3; the stack climbs n -> n - f, 3 levels a day up for one end, down for the
    other. m in halvings counting f: m_p/m_e = 2^(f_e - f_p) = 64; 1836 needs 1.807 halvings per unit of f.
P5. (d) the hand: the walk's flip at mass m and -m has the same rest energy and the same overlaps |cos(m t)|; only the
    sense of the flip turns: ratio 1.
P6. The u table: 1/alpha_em = 120/(1 - u^2) = 120, 128, 160 and the pole at u = 0, +-1/4, +-1/2, +-1; PDG's
    1/alpha(M_Z) = 127.951(9) (review 93): none within its error; 128 nearest, 0.049 = 5.4 sigma above.
P7. Nothing lands within 1e-3: the muon and tau are not tested as a second check.

## Tested

Tests written first and seen red (`src/python/physics/tests/modem/modulation/test_one_seesaw.py`, new sections 5 and 6, 14
tests; the green law `test_the_shares_swap_is_the_mercator_flip` FAILED on the missing `mass_scale.ends_by_the_shares`, the
expected failures on the missing functions). Then the code, in `physics/modem/modulation/mass_scale.py`: own_clock,
ends_by_the_shares, share_exponent_for, per_carrying_tick, halvings_of_the_day_sum. Every expected failure checked to
fail by AssertionError (identity decorator), with the value it reaches.

## Results

3 new green laws, 11 new expected failures (the module: 5 green, 22 expected failures).

### Laws (green)

- Over all 240 roots: counts(-r) = counts(r); f(-r) = -f(r), s2(-r) = -s2(r), level_after_a_day(-r) = -level(r). On the
  seesaw of slot 0, proton root (1,2,2,3,3,3,2,1) (Lbar) and electron root its opposite (L): (E, Q) = (15, 15) both,
  f = -3 and +3.
- The shares swap is the Mercator flip:

      (alpha, omega)(-u) = (omega, alpha)(u),   N(u) = alpha/omega = (1 - u)/(1 + u) = e^(-2 phi),  u = tanh phi,
      alpha^a omega^b (u) / alpha^a omega^b (-u) = N(u)^(a - b),     N(-1/4) = 5/3.

  So the brief's candidates (a) and (b) are one family: every reading in the shares, or in e^phi, gives the ends a ratio
  that is a power of 5/3 at the reading point (of 3/2 at the own swing 1/5).
- 1/alpha_em(u) = 120/(1 - u^2): 120, 128, 160 at u = 0, +-1/4, +-1/2; alpha_em(+-1) = 0; even in u; only +-1/4 of
  these gives a whole power of two (run 2766, over all rational u: -1/4 and -7/8).

### The odd readings (target CODATA 2022 m_p/m_e = 1836.15267343)

    reading                                         m_p/m_e        m_e = m_p/ratio vs CODATA m_e    state
    (a) own shares swapped, N = E/Q                 1              1836.15 x                        expected failure
    (a) clock at the reading point, N(-1/4)/N(1/4)  25/9 = 2.778   661.0 x                          expected failure
        psi = 2 omega                               3/5            3060 x (proton lighter)          (in the message)
        light speed N/psi^2                         (5/3)^4 = 7.72 237.9 x                          (in the message)
        any alpha^a omega^b: (5/3)^k, needs k =     14.712         (k = 15: 0.863 x; k = 14: 1.439 x) expected failure
    (b) e^(-Q u), per carrying tick, Q = 15         e^(15/2) = 1808.04   1.0155 x (1.53 % low ratio) expected failure
    (b) e^(-Q phi), per carrying tick               (5/3)^15 = 2126.82   0.8633 x (15.8 % high)      expected failure
    (c) 2^-f, f = -+3                               64             28.69 x                          expected failure
        needs 1.807 halvings a unit of f
    (d) hand flip at m and -m                       1              1836.15 x                        expected failure

[P1 to P5 held; P3's (5/3)^15 was 2125.8 by hand, 2126.8 computed: a slip, fixed.]

Nothing lands within 1e-3. The nearest is e^(15/2) = 1808.04, 1.53 per cent low: in the exponent, ln 1836.15 = 7.5154 =
30 x 0.25051, so the reading would need |u| = 0.25051 per tick of the day, not 1/4. A guide, no mechanism; the muon and
tau were therefore not tested as a second check (as a guide only: in powers of 5/3 they would need k = 10.44 and 15.96).

### The u table (target PDG 2024, review 93, eq. 93.4: 1/alpha(M_Z) = 127.951(9))

    u        1/alpha_em = 120/(1 - u^2)    against 127.951(9)          state
    0        120                           -7.95                       expected failure
    +-1/4    128 = 2^7                     +0.049, 5.4 errors: nearest expected failure
    +-1/2    160                           +32.05                      expected failure
    +-1      pole (alpha_em = 0)           -                           expected failure

The 128 at the reading point carried down to 1/alpha(0) is test_screening_targets' (the +0.070 anchor offset against the
review's 127.930); not repeated. [P6 held]

## What would be put in

Nothing new is put in. Each odd reading lands only with a free number: the exponent 14.712 in powers of N at the reading
point, 1.807 halvings per unit of f, or |u| = 0.25051 per carrying tick. Choosing any of them would be a put-in (a number
with its price), so none was chosen; each stays an expected failure naming its number. Read: reading_share (ansatz) for
u = -1/4.

What this says: the odd readings the package can form on one seesaw are of three kinds, the shares (powers of N, which
the swap inverts), the day sum (whole numbers +-3, counted in halvings), and the hand (even). None of them carries
log 1836 = 7.515 without a free exponent. With run 2779 (no even reading tells the ends apart) the seesaw alone does not
give m_p/m_e; the lead stays the proton read off the seesaw, as three quarks (CRY-NEW-178: the 1836 is binding).

## Slips

- A probe printed the ends' counts and day sums before the predictions were written (said above).
- (5/3)^15 written as 2125.8 and (5/3)^14 as 1275.4 by hand; computed 2126.8 and 1276.1. Fixed in the messages.
- The brief says only +-1/4 gives a whole power of two; run 2766 found u = -7/8 (1/alpha_em = 512) as well, over all
  rational points. Among the brief's points 0, +-1/4, +-1/2, +-1 only +-1/4 does; the test says so and cites 2766.

## Limits

- The odd readings tried are the natural ones of each kind named in the brief, not every function odd in r: a
  combination of f and s2 with a free coefficient can fit anything and was not built.
- The electron's root is the slot's (L, a doublet), the proton's opposite; the dictionary's e (E, Q = 24, 6, f = 6) is a
  different root and was not read as an end of this seesaw.
- The hand was read at one mass (m = 0.3) on the walk at rest; the flip's evenness in m is exact in the walk's form
  (cos m, |cos(m t)|).
- Not in Lean; no hostile read; no site work.
