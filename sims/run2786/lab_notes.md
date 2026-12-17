# Run 2786: a body of four chronons

The owner, 18 Dec: "what is matter made of? I don't see a body in there. So a body consists of 4 things. And we never
put 4 chronons together." His picture of 7 Dec, built literally: four different chronons, one per frame of the
4 x 30 ticks; for each the projection is calculated on its own; the four are put together at the modem; nothing about
position inside any calculation; one step, synchronized.

## Searched first (registry.py find, seen.py; twice, different words)

"four chronons", "body frame", "four frames position", "turn of four", "colourless set", "body of four",
"time-like body four frames". What exists:

- CRY-1511 to CRY-1515, CRY-1564, CRY-1611 to CRY-1614, CRY-1721, CRY-1734 to CRY-1738 (modem.stack.frame): ONE root
  read four times, frame (f(C4^i a)), i = 0..3, under the turn of four; ladder F..F+3, <v, v> = -(3/4) T^2 + 5.
  CRY-1738: several roots' ladders added link by link (each root on all four links).
- CRY-NEW-189, 190 (hydrogen over four frames of the turn of four), CRY-NEW-209 (the screen: four bits on the null
  links give a point of R^(3,1)), CRY-NEW-191, 192.
- CRY-1619: four chronons that ALL meet (every product -1) do not exist in E8; at E12 four perpendicular roots do.
- CRY-1724: four perpendicular electron roots: none.
- CRY-NEW-567 (run 2783, modem.stack.headings): E12's form on the links Q(d) = |d|^2 - (sum d)^2.
- Runs 2781, 2782 (modem.demodulation.meeting): the meeting is demodulation of the joined day; two-root sets with
  the sum a + b number 120, 28, 7, 1, 1 for <a, b> = -2, -1, 0, 1, 2.
- modem.screen.meeting_rule (run 2728): the raster hop's rule (a walk, one link a tick): not used here (the brief: no
  walk with sub-steps).

NEW here: four DIFFERENT chronons, one per frame, each frame's projection its own day sum, never the turn of four;
the meeting read by demodulation; a census of all quadruples.

## What is built (literally)

    projection of one chronon over its frame   f(a) = sum_(t<30) g_t(a) = <a, b>        (one calculation, no place)
    the body at the modem                       d = (f(a_1), f(a_2), f(a_3), f(a_4))  on E12's four links n_i
    E12's form                                  Q(d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2,  T = sum d = f(a_1+..+a_4)
    m^2 = -Q(d) = 2 e_2(d) = 2 sum_(i<k) f_i f_k
    a pair meets   the joined day g(a) + g(b) demodulates into a pair other than {a, b}   (a choice: see slips)
    a body keeps meeting   its meeting graph on the four is connected (a stricter reading: all six pairs meet)

## Predictions (written BEFORE computing)

P1 light: one chronon, three frames empty, d = (f, 0, 0, 0): Q = f^2 - f^2 = 0, null for every root with f != 0
   (algebra, certain). The roots with f = 0 give nothing (zero vector): I guess 30 to 70 of them.
P2 bodies: NOT all time-like. With f = -6Y symmetric about nought and meetings weakly tied to sign, I expect among
   connected quadruples roughly 45 % time-like, 45 % space-like, a few per cent null and zero. Target 3 red, stays an
   expected failure, unless the census shows a selection.
P3 covariance: a Weyl element u on all four changes d_i to <a_i, u^-1 b>; Q kept for every body iff u b = +-b
   (then d is kept or negated). Reflections s_r with <r, b> = 0 keep d exactly; the others break Q for some body.
   Target 4 (Lorentz invariance from the same Weyl element) red, expected failure. Exchanging which chronon sits in
   which frame (S4) keeps Q exactly (Q is symmetric): a finite invariance only.
P4 Newton's first law: green by structure: the day sums repeat every day (w b = b, w^30 = 1), so the body's place
   after n days is n d: uniform motion, |v| = |x| / ((sqrt 3/2) T) < 1 exactly when time-like.
P5 m_p/m_e = 1836.15...: unreachable: |f| <= 6 gives m^2 <= (3/4) 24^2 = 432 and the least positive m^2 is 2, so a
   mass ratio at most sqrt(216) = 14.7. Expected failure with the number.
P6 census: C(240, 4) unordered quadruples of distinct roots; a pair meets with probability 183/239 = 0.77, so I
   expect 90 to 97 % of quadruples connected.

## Red, then green

Red (tests first, before modem/body.py existed):

    ImportError: cannot import name 'body' from 'physics.modem'

Green (python -m physics.tests.modem.test_body, 21 s with the census on disk, 27 s to compute it once):

    ok    test_target_four_chronons_give_one_four_vector_of_four_projections
    ok    test_target_light_is_null_and_moves_at_c
    ok    test_the_meeting_is_demodulation_and_keeps_every_day
    xfail test_target_bodies_are_time_like_and_move_below_c
    ok    test_a_body_of_one_sign_is_time_like
    xfail test_target_the_same_weyl_element_on_all_four_keeps_the_rest_mass
    ok    test_what_keeps_the_four_vector
    ok    test_target_newtons_first_law_a_free_body_moves_steadily_below_c
    xfail test_target_the_proton_to_electron_mass_ratio
    ok    test_the_census_of_four_chronons

## Results (exact integers; package modem.body)

- Day sums over the 240 roots: f = -6 .. 6 with counts 5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5.
- B1 green: d = (f(a_1), .., f(a_4)), one calculation per chronon; 4Q = |2x|^2 - 3T^2 checked; Q is the links' Gram.
- B2 green: light (one chronon, three frames empty) is null, v^2 = 1 exactly, for all 212 roots with f != 0, on any
  link; it meets nothing. The 28 roots with f = 0 show nothing.
- Meeting: demodulation of the joined day has an outcome besides the pair exactly when <a, b> <= 0 (checked on the
  pinned pairs; the census uses the product). The tick keeps products, so meetings repeat every day.
- B7 census (C(240, 4) = 134,810,340):
      part            count          time-like     null        space-like    nothing
      all             134,810,340    49,050,080    3,269,102   82,470,683    20,475
      body            129,745,140    45,999,586    3,153,706   80,571,773    20,075
      all six meet     23,313,780     5,336,810      520,456   17,450,296     6,218
      apart             5,065,200     3,050,494      115,396    1,898,910       400
  Distinct four-vectors among bodies (up to frame order and sign): 373 time-like, 19 null, 524 space-like, 1 nothing.
  Bodies' m^2 from 2 to 300.
- B3 MISSED: 35.5 per cent of bodies are time-like. The more the four meet, the more space-like (all six meet: 22.9
  per cent time-like; apart: 60.2): <a, b> <= 0 tends to give opposite day sums, and m^2 = 2 sum f_i f_k.
- B4 MISSED: none of s_0 .. s_8 keeps every body's m^2; of the 120 reflections exactly the 14 in the 28 roots of day
  sum nought keep it (and they keep every day sum); -1 negates d. The frames' S4 keeps m^2 and |x|.
- B5 green: the projection over any thirty consecutive ticks is the day sum (start 0, 7, 29 checked), the place after
  n days is n (T, 2x), at rest iff the four day sums are equal, v^2 < 1 on time-like bodies.
- B6 MISSED: proton (u u d of the dictionary, one frame empty) d = (-1, -1, -1, 0), m^2 = 6, v^2 = 1/9, keeps
  meeting; neutron the same; electron (left, right, two frames empty) d = (3, 6, 0, 0), m^2 = 36, v^2 = 11/27.
  Ratio of masses 0.41; the largest possible, sqrt(300/2) = 12.25, against 1836.152673426 (CODATA 2022).
  The proton with a fourth chronon x: m^2 = 6 - 6 f(x); it keeps meeting in 231 of the 237 choices, m^2 from -30
  to 42; at rest only with a fourth of f = -1, d = (-1, -1, -1, -1), m^2 = 12.

## Predictions against results

P1 right (null, speed 1); the count of f = 0 roots, 28, just below my guessed 30 to 70.
P2 wrong in the split: I guessed about 45/45; it is 35.5 time-like, 62.1 space-like, 2.4 null. Right that B3 misses.
P3 right: only reflections keeping b keep m^2; -1 negates.
P4 right. P5 right in kind; the bound is lower than I said: bodies reach m^2 <= 300, not 432, because the five roots
of f = 6 have products +1 with each other, so they never meet (four of them, d = (6, 6, 6, 6), m^2 = 432, are
'apart', time-like but not a body). P6 right: 96.2 per cent connected.

## Slips

- First test draft read the census with the key "body" for the count; renamed "count".
- The first covariance test looped in Python over 240 reflections x 4723 bodies (too slow, stopped); replaced by
  modem.body.day_sums_under (all 240 day sums after u at once).

## Limits

- The meeting's reading (connected graph of pairs with <a, b> <= 0) is this run's choice; the stricter 'all six meet'
  is counted, and other readings (sum a root, <a, b> = -1) are not tried. Neither is entered in the ansatz ledger.
- One number per frame (the day sum): the frame's thirty bits are summed before they reach the links. A finer reading
  (bits per tick on the link) is the walk the brief rules out.
- 'Up to the obvious symmetries' is read as distinct four-vectors up to frame order and sign; orbits under the
  stabiliser of b were not counted.
- The proton's fourth frame is left empty: the structure does not say what fills it.
