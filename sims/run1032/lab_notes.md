# Run 1032: the rules that mix kinds of the same sort (2026-11-18)

Run 1031 gave each of the thirteen kinds of pattern on the 27 links a sign. A turning rule that treats the
directions alike may also mix kinds of the same sort: the four kinds of one number among themselves, the three
kinds with a direction, the two with two directions, the two with the diagonal parts. That is a continuous
family. Probing; nothing adopted. Survey, do not pick.

## By hand, before the run

What matters at long wavelength. A thing travels when the rule treats it and its partner alike, and going one
link turns the one into the other. So a survey of rules is a survey of choices: which mixture of kinds is the
thing, and which mixtures are its partner. The speed is how strongly going one link connects them.
- A field of one number: any mixture of the four kinds of one number, with a mixture of the kinds with a
  direction as partner. Always alike in all directions. Its speed runs from 0 to some largest value.
- A thing with a direction: a mixture t of the three kinds with a direction; partners among one number, two
  directions, diagonal parts. It is alike in all directions only if the two-direction part and the diagonal
  part of the partner are matched (together they are one stress). Then, with c_T the speed across its direction
  and c_L along it,   c_L^2 = (4/3) c_T^2 + (what the one-number partner adds).
  Prediction V1: in every rule that is alike in all directions, c_L >= 1.155 c_T. Across and along never
  travel at the same speed. (Run 1031: 1 or 0.816 or 0.943 against 0.577; all obey it.)
- A thing with two directions (five numbers: the two-direction part and the diagonal part together). Its
  partners are the odd kinds: with a direction (3 kinds), "three more" (1), all three directions (1).
  Partners with a direction alone carry only the parts of it that point along the motion. For the two parts
  that are across the motion in both directions to travel, the partner must contain all three odd sorts,
  matched. I do not know whether the 27 links allow that.
  Prediction V2 (a guess): if it exists, all five numbers travel, at three speeds (one, two and two).

## The run. `mixed1032.py`

  check      the long-wave speeds from the link operator against run 1031 for two of its rules
  one        the largest speed of a field of one number
  direction  random mixtures and a search for rules alike in all directions: c_T and c_L
  two        the same for a thing with two directions; which partners; the speeds of its five parts

## Results (`res_check.json`, `res_one.json`, `res_direction.json`, `res_two.json`, logs)

check. The link operator reproduces run 1031: the third kind with a direction, all even kinds as partner:
speeds 1.0, 0.5774, 0.5774, the same in all ten directions (3e-16); all three directions with two directions: 1.0.

one. A field of one number with every kind of direction as partner: by mixture its speed is at most
0, 0.577, 0.816 or 1 (the four independent mixtures). The fastest mixture has weights 8 : 12 : 6 : 1 over the
four kinds, which is the pattern "moved on every axis, never stayed": the eight diagonal links. So the fastest
field of one number in the whole family is the papers' own field, on its own eight links, at speed 1.
(The four kinds alone: 0.816, 0.745, 0.667, 0.577.)

direction. 120 searches, all ended at a rule with the same speeds in all directions.
  speed across its direction: 0.02 to 0.576 (the largest found is 1/sqrt(3) = 0.577 to three digits)
  speed along its direction: 0.04 to 0.91 (run 1031 has 1.0)
  along over across: 1.1547 to 10.7; without a one-number partner exactly 1.1547 = 2/sqrt(3) in all 60 cases
V1 held: along is never slower than 2/sqrt(3) times across. And the speed across did not exceed 1/sqrt(3) in any
rule found, so a direction never travels across itself at the field's speed.

two. For a thing of five numbers (two directions with the diagonal parts), with every combination of partners:
in every rule found with the same speeds in all directions, two of the five parts do not travel.
  partners with a direction only:                 speeds like (0.31, 0.27, 0.27, 0, 0)
  with a direction and three more:                (0.71, 0.71, 0, 0, 0), (0.59, 0.51, 0.51, 0, 0)
  with a direction and all three:                 (0.54, 0.47, 0.47, 0, 0), (0.51, 0, 0, 0, 0)
  all three sorts:                                (1.0, 0.60, 0.60, 0, 0), (0.70, 0.70, 0.17, 0, 0)
  three more and all three:                       (0.91, 0.29, 0.29, 0, 0)
A second search that rewards rules in which the slowest part moves found none either, with no, one or two
mixtures of the kinds with a direction among the partners: the best were (0.98, 0.13, 0.13, 0, 0),
(1.0, 0.71, 0.71, 0, 0) and (1.0, 0.71, 0.71, 0.0001, 0.0001). With three mixtures, that is with every
odd pattern as partner, all five parts travel (speeds near 1.03, 0.94, 0.77, 0.55, 0.43), but not alike in
all directions: the best the search reached was a spread of 0.04 over the ten directions. So all five can
travel, or the speeds can be the same in all directions, but not both in anything found.
V2, my guess, failed: I did not find a rule in which all five travel. At most three do.
What does travel of it, worked out for motion along an axis: the xy part goes with "all three directions" as
partner (speed up to 1); the part xx - yy goes with "three more"; the parts xz and yz go with a direction and
with three more; the part along the motion goes with a direction. So the pieces of a two-direction thing
travel only as partners of other things: of a direction, or of the one-number field "all three directions".
A caution on my measure. "The same speeds in all directions" is weaker than "the same in every respect". In
some of these rules the xy part travels along an axis and the part xx - yy does not, though a turn by an
eighth of a circle would exchange them; the cube has no such turn. The travelling direction of run 1031 does
not have this defect (its two speeds across are equal).

Summary of run 1032.
- Mixing kinds moves the speeds continuously, but not without bound.
- Fields of one number: any speed from 0 to 1; the fastest is the papers' field on the eight diagonal links.
- A direction: travels in a whole family of rules; across its direction at most at 1/sqrt(3), along it at least
  2/sqrt(3) times faster. It never travels at one speed, and never across at the field's speed.
- Two directions: never travels as a thing of its own in what I found; three of its five parts at most, and
  those as partners of other things.
- Limits: long wavelengths; random searches, not proofs (the bound 2/sqrt(3) is by hand and was met exactly;
  the bound 1/sqrt(3) and the "at most three of five" are from searches only); the 27-link walk is a
  construction for the probe.
