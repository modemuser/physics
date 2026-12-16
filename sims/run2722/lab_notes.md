# Run 2722: hidden choices in the plate: the sign table (rule 2, rule 21)

Test-driven physics: the targets and guards come first as tests (tests/machine/test_hidden_choices.py), seen red, then
the math's choice in the package (machine.signs; one in-place edit of machine.plate's _sign_table). No scripts here; the
tests are the run.

## Searched first

The coordinator's search (brief, two sets of words, registry.py find and seen.py):

- `charge sign neutral root`: CRY-028 (which combination is the electric charge: a put-in), CRY-212, CRY-240, CRY-257,
  CRY-295, CRY-314, CRY-322 (half-day weakpair reflections: neutral and charged halves), CRY-435; headlines HL-29,
  HL-53, HL-59 (exchange sign from the second factor, no conserved charge), HL-62, HL-75.
- `positive roots orientation`: CRY-334, CRY-657, CRY-682, CRY-972, CRY-1765 (E13 bits across five reflection orders),
  CRY-1773, BOT-180, BOT-333 (the forced place rule at eight links is minus E8's mirror in the all-halves root).
- Coordinator: run 2719 (CRY-NEW-513, uncommitted) named _SIGN the plate's only table that tells alpha from -alpha
  beyond W(E8) and the one place a CP-odd rule could come from; run 2718 (CRY-NEW-512) CPT on the plate.

What is new relative to run 2719 (CRY-NEW-513): 2719 named the table; here every table the plate builds at import is
checked against the listing order of E8's roots, the neutral roots' sign is traced to its source, and the claim about
CP is tested.

## The setting

    _SIGN(a) = sgn Q(a)                              Q(a) != 0   (194 roots; Q from the labels, physics.particles)
    _SIGN(a) = +1 if index(a) < index(-a) else -1    Q(a) = 0    (46 roots, 23 pairs: the listing order of e8.ROOTS)
    used once: the 'light' meeting's start, hidden(a) = a if |sigma(a)| = 2, else -_SIGN(a) u2.

## Predictions (by hand, written before any computation of this run)

1. The guard. Relisting e8.ROOTS (the swap a <-> -a of every pair, and a random order) and rebuilding the plate, every
   table mapped back by the root vectors is the same, except:
   - _SIGN, red on exactly the 46 neutral roots under the swap (all 23 pairs reversed);
   - the numbering of the rings (RINGS, RING_OF) and each ring's first root: e8.orbits walks ROOTS in order. The rings as
     sets are the same. A labelling of the output (ring_counts), not a choice the dynamics reads.
   Green: TICK_PERM, TICK_INV, HOP, SIGMA, D60, TICK_POW, PROD, REFL, NEG, U2POS, U2NEG (one root each with
   sigma = +-2), THETA, BIT, PURE, KIND, CHARGE, DAYSUM, INVERTER, REVERSE_ROOT, WINV_THETA, BOUNDARY, BIT_BOTH.
2. Where the listing order comes from. e8.ROOTS is sorted lexicographically by the coefficients on the simple roots,
   and a root's coefficients are all >= 0 or all <= 0, so of each pair the negative root is listed first:
       _SIGN(a) = -sgn ht(a)   on the 46 neutral roots,   ht(a) = <a, rho> = sum of a's coefficients.
   The listing's choice is the positive system's, with a minus sign. Candidates:
   (a) sgn ht: a function of the positive system. The nine reflections of the tick fix the simple roots up to one
       overall sign (the diagram is connected: eps_k <a_k, a_l> <= 0 on every edge forces eps_k = eps_l), and theta in
       the hop fixes that sign (theta is the highest root of one of the two systems; -theta would reverse every hop).
       So (a) adds no choice beyond the hop's theta: forced, given the plate. Which sign of ht goes with which light is
       the same convention as "positive charge hides -u2".
   (b) the tick's frame: the day sum (the w-fixed reading, the hypercharge's direction) is w-invariant and odd but zero
       on some neutral roots (predicted: on those with hypercharge 0), so it cannot settle all 23 pairs. The first
       nonzero bit of the day from tick 0: defined on every root (no root is orthogonal to all thirty w^t theta), but
       not constant on the rings, so it depends on which tick is tick 0 (a second choice). <a, rho_tick> with rho the
       Weyl vector is (a). If the sign came from the tick's direction it would be BOT-368's hand; predicted it does not.
   (c) The choice is not needed on the plate: for any two odd tables the light plate's picture, the multiset of
       (pixel, shown root) at every tick, is the same; the hidden roots differ by negating the matter root in every
       neutral (matter, light) pair. What differs is which of the two chronons of a meeting takes which light, seen in
       the per-chronon link coordinates c (the lifted 3+1 place) when the two arrive on one pixel with different c.
       Predicted: an electron-positron pair (or a neutral pair) on one pixel: identical chronon by chronon; a gas from
       many pixels: the same picture, different per-chronon c.
3. Effect. The table -sgn ht equals the listing's exactly: the edit changes no behaviour and no test. With +sgn ht the
   picture is unchanged, and the plate tests (which compare a plate with itself under C, P, Theta) pass.
4. CP. Either odd table keeps CP exactly: hidden(-a) = -hidden(a), so C maps the light start to the light start, and P
   does not touch roots. Run 2719's claim needs care: HOP, BIT, SIGMA and CHARGE are odd too and tell alpha from -alpha;
   an odd table breaks C only when a rule uses it unevenly (acts where s(a) > 0 and not where s(a) < 0, without
   carrying the act over). The light rule does not. Predicted: CP share 0 on the light gas with either table; a toy
   rule "act only where s(a) > 0" breaks C (so an odd table is a possible ingredient, not a break by itself).

## Results

All in tests/machine/test_hidden_choices.py (11 ok, 1 expected failure, about 3 s). Package: a new module
machine.signs (heights, simple_sign_choices, theta_is_dominant, day_sums, first_bit_signs, sign_table) and one in-place
edit of machine.plate._sign_table, which now returns signs.sign_table(). No Setting added or read.

Red first: the module failed at import (no machine.signs); with signs written and _sign_table not yet edited the guard
was red on exactly one table: under the swap (every root in its opposite's place) _SIGN changed on 46 roots, under a
random relisting on 22; the ring numbering changed too (RING_OF on 238 and 240 roots, RINGS' order). After the edit
the guard is green on every table but the ring numbering.

1. The guard. The plate builds 36 tables at import (capital names assigned at module level, read from the syntax tree;
   each declared with how it carries the roots, so a new table is checked the moment it is written). Rebuilt in a fresh
   interpreter with e8.ROOTS relisted, mapped back by the root vectors:
       green (functions of the roots, the tick, theta and the labels): R, C, TICK_PERM, TICK_INV, _G0, HOP, U2, SIGMA,
       SPACE2, LAYOUTS, D60, _COL, TICK_POW, PROD, REFL, NEG, THETA, BIT, U2POS, U2NEG, PURE, KIND, CHARGE, DAYSUM,
       LOOP, THROW, TH8, INVERTER, REVERSE_ROOT, _WINV, WINV_THETA, _E_BOUNDARY, BOUNDARY, BIT_BOTH, and the rings as sets;
       red before the edit: _SIGN on the 46 neutral roots (green after);
       red, kept as an expected failure: the rings' numbering and each ring's first root (RINGS, RING_OF): e8.orbits
       walks e8.ROOTS. Read by no rule of motion, only by Plate.ring_counts' index; e8.orbits is not this run's file.
2. The source of the listing's choice: e8.ROOTS is sorted and a root's coefficients have one sign, so
       index(a) < index(-a)  <=>  ht(a) < 0,     and the old rule on the neutral roots was  _SIGN(a) = -sgn ht(a).
   The listing's choice was the positive system's all along, with a minus sign.
   The math: of the 2^8 sign choices eps, eps_k a_k is a simple system only for eps = +1 and eps = -1; theta is
   dominant and positive only for eps = +1 (ht(theta) = 29, the largest). So the tick's reflections fix the positive
   roots up to one sign and the theta the hop reads fixes the sign: (a) adds no choice the plate does not already make.
   Candidates on the 23 neutral pairs:
       10 pairs L, Lbar (sigma = +-1):  hand = sgn f = sgn sigma = +1 on every L (f = day sum = -6Y, the same on a whole
                                         ring). The height is not one sign on the name: L 34 has ht < 0, the nine other L ht > 0.
       13 pairs gluon (3), ring (10) (sigma = 0): a and -a carry one name; hand, f and sigma are 0: no label and no
                                         reading of the whole day tells them apart. The height does; so does the first
                                         nonzero bit of the day from tick 0 (nonzero on every root, odd, but not one sign
                                         along a ring: it reads which tick is tick 0); the two agree on 18 of the 46.
       <a, rho> with rho the Weyl vector is the height, (a).
   (b) is not BOT-368's hand: the w-invariant reading (f) is zero exactly where the choice is read.
   (c) Is the choice needed? The light meeting turns (a; h), (-a; -h) only when |sigma(h)| + |sigma(a)| = 2, so the
   matter root has sigma = 0: the table is read on the 126 roots with sigma = 0 and on no other. Of the neutral roots
   it is read on the 26 gluon and ring roots, never on L or Lbar (flipping the L pairs changes nothing, chronon by
   chronon). Where it is read, the plate's picture does not see it: for any odd table, at every tick the same count of
   (pixel, shown root), and the hidden roots the same up to Psi (negate the hidden root where the matter root's sign
   differs); annihilation (a; h), (-a; -h) -> (h; a), (-h; -a) and its reverse commute with Psi as counts on a pixel.
   It decides only which of the two on a pixel takes which light, which shows in the places on the four links when the
   two came to the pixel by different link places (the gas: differs; a gluon pair started together: the same count).
   So no candidate is forced by the dynamics; (a) is forced by the plate's own structure and reproduces the old table.
3. The effect: the math's table, sgn Q then -sgn ht, is the old table exactly, so nothing the plate does changes.
   Touched tests after the edit: test_plate 27 ok; test_cpt 13 ok, 5 expected failures; test_plate_guards 12 ok;
   test_arrow 10 ok, 3 expected failures (unchanged counts).
4. CP. With either choice on the neutral pairs, and with every sign flipped, CP holds from the start, chronon by
   chronon (the gas and a gluon pair): the table is odd, so hidden(-a) = -hidden(a) and C carries the start to the
   start; P touches no root. A table even on the neutral pairs breaks CP on the gas. So the sign table cannot break CP
   as the light reads it, and run 2719's sentence needs correcting: an odd table tells a from -a and still commutes
   with C (as the hop does, g(-a) = -g(a), and HOP, BIT, SIGMA, CHARGE are all odd); what a CP-odd rule needs is a
   table read unevenly (acting where s(a) > 0 and not where s(a) < 0), not merely a table that tells a from -a.
   The CP target (test_arrow.test_target_cp_is_broken) stays an expected failure; its reason names _SIGN as the one
   such table, which this run corrects in its notes only (test_arrow is not this run's file).

Predictions: 1 HELD (the ring numbering as predicted; _SIGN on exactly 46 under the swap). 2 HELD (-sgn ht exactly;
(a) forced by the reflections and theta; the day sum zero on 26 neutral roots, gluon and ring, predicted "those with
hypercharge 0": HELD; first bit not one sign on rings: HELD). Not predicted: the table is read only where sigma = 0,
so the L pairs' sign is never read, and the read pairs are exactly those no label tells apart; the height not one sign
on the name L. 3 HELD (identical table, no test changed). 4 HELD.

The leftover, for the coordinator (rule 2): which light goes with +1 (the convention "positive charge hides -u2",
Franklin's sign with it) and which canonical reading settles the 13 self-conjugate pairs (the height, not the first
bit) are two choices the plate's picture does not see; they move only the link places of the two chronons of a
meeting. If they are to be Settings: name light_start_sign, value "sgn Q, then -sgn ht (positive system)", meaning
which light a matter chronon with sigma = 0 hides at the start of the meeting 'light', price one bit (the overall sign)
plus the pick of the height among the readings that tell a self-conjugate pair apart; seen by nothing on the pixels.

## Slips

1. The first draft of the effect tests used an L pair and a Psi that also negated a light's hidden copy of itself;
   the L pair never annihilates (sigma = +-1), which is how the reading "the table is read only where sigma = 0" was
   found; both fixed before the tests were run green (the gas test then passed for every table).
2. Scratch scripts in the scratchpad, not kept (rule 5b).

## Limits

One gas (fixed seed, 24 ticks) and one gluon pair; labels of reading A; the relisting is checked on two orders (the
swap and one random). No Lean. test_paper: one more expected failure (the rings' numbering) and a module
(hidden_choices) the letter's groups and the article's appendix B do not yet list; not edited (paper/ not touched).
