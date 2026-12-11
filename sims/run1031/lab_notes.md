# Run 1031: two steps away (2026-11-18)

Do not privilege one rule, or a number of rules. Where several rules are possible they are all true in a
way and show different things. Look two steps away and see what is there. Probing; nothing adopted.

## The set-up (by hand, before the run)

Watched at every second step, a thing on the lattice has moved by -2, 0 or +2 along each axis (paper I and II:
the two-step picture). That is 27 displacements: staying (1), along an axis (6), across a face (12), along a
body diagonal (8). Take amplitudes on these 27 links, as run 1030 took them on the 8 links of one step: one
step of this walk is "go your link, then be turned around at the site".

Patterns. Along one axis the three displacements -2, 0, +2 carry three patterns: all equal, by direction (odd),
and "moved or stayed" (even). The 27 patterns are the products over the three axes. The symmetries of the cube
sort them into thirteen kinds that they do not mix:
  one number:                  4 kinds   (nothing; moved-or-stayed on one, two, three axes)
  a direction (3 numbers):     3 kinds   (one axis by direction, the others all equal / one of them moved-or-
                                         stayed / both moved-or-stayed)
  two directions (3 numbers):  2 kinds   (the xy, yz, zx patterns; with the third axis all equal or moved-or-stayed)
  the two diagonal parts (2):  2 kinds   (which axis moved; which pair of axes moved)
  three more (3 numbers):      1 kind    (direction on one axis, the difference of the other two moved-or-stayed)
  all three directions (1):    1 kind
A turning rule that treats directions alike and keeps the thirteen kinds apart gives each kind a sign: 8192
rules, 4096 up to an overall sign. (Rules that mix kinds of the same sort, for example the three kinds with a
direction, are a continuous family and are not surveyed here.)

What I expect: I do not know. Run 1030's reasoning says a pair of kinds travels when the rule treats them
alike and going one link mixes them. With 27 links there are many such pairs, so I expect rules in which
something with a direction travels; whether alike in all directions I cannot tell beforehand.

## The run. `two1031.py`

For every rule: the speeds of the 27 modes at long wavelength in four directions (an axis, a face diagonal, a
body diagonal, an odd direction); how many travel; whether alike in all directions; and for the rules that are
alike in all directions, which kinds of pattern the travelling modes are made of.

## Results (`res_two.json`; exploration, no prediction to check)

4096 rules. How many of the 27 modes travel at long wavelength, and whether alike in all directions:
    travel   alike   not alike
    0        1
    2        5
    4        10      2
    6        13      16
    8        11      53
    10       8       108
    12-26    0       3869
So 48 rules are alike in all directions, and none of them lets more than 10 of the 27 travel.

What travels in those 48:
- Fields of one number (a pair of modes each: one number with a direction as its partner). Their speed depends
  on the rule: 1, 0.943, 0.905, 0.882, 0.816, 0.745, 0.667, 0.577, 0.471, 0.425, 0.333, 0.182, 0.147 sites per
  original step all occur.
- The pair "all three directions" with "two directions" at speed 1, as on the eight links.
- New: a thing with a direction. In 4 + 4 + 6 of the rules a group of six modes travels together (four at one
  speed, two at another). Checked for the simplest such rule (all kinds pass except "a direction, with both
  other axes moved-or-stayed"): the two modes at speed 1 have their direction along the motion; the four at
  speed 0.577 = 1/sqrt(3) have it across the motion, in two polarisations. Its partner, what it turns into and
  back as it travels, is made of the two-direction patterns, the diagonal parts and one number: the patterns
  of a stress.
  Other rules have the same group with 0.816 or 0.943 in place of 1 for the motion along.
- Not found: anything of five numbers (two directions) that travels as a group of its own.

Readings, with care.
- On the links two steps away a direction can travel, alike in all directions, which it cannot on the eight
  links of one step. Its partner is a stress. So the two things the model lacks, something with a direction
  and something with two, appear together here as one travelling pair.
- It is not the label as the papers need it: across its direction it travels at 1/sqrt(3), not at the field's
  speed. Whether rules that mix kinds of the same sort (not surveyed: a continuous family) make the two speeds
  equal, or equal to the field's, is open.
- Our point about not privileging one rule: the eight rules of run 1030 already contain three things we know
  from elsewhere: the field (the mean passes), movers that keep their direction (everything passes straight
  through), and something that goes one link and comes back (everything bounces). The 4096 here contain many
  fields of one number at different speeds and the travelling direction. Different rules, different things.

Limits. Long wavelengths only. Rules that give each of the thirteen kinds a sign only. The 27-link walk is my
construction for this probe: the papers' two-step picture is two steps of the field's rule, which is one of
these things and not all of them.
