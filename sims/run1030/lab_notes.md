# Run 1030: what could a site do differently? (2026-11-18)

All we have is a flow of zeros and ones; a tick is a zero, a bit is a one; one thing flowing. Probe what
a moving body could do differently at a site. Probing; nothing adopted.

## By hand, before the run

Two different questions.

A. A body writes unevenly onto its eight links. Today what is written adds the same amount to each of the
   eight movers that leave a site. Let a body add w(e) instead, with the eight w adding up to zero (more on
   the links ahead, less behind). By `links_two_steps` nothing new can travel. What it does: one step later
   each neighbour's reading has changed by an eighth of what arrived on its link, and from then on the reading
   obeys the rule again. So uneven writing is the same as ordinary writing, one step later, at the eight
   neighbours, with the amounts w(e) / 8 (in the units of the reading). For w(e) = j.e that is minus the
   lattice divergence of j: a source of the same field, in a different place. Nothing new.
   Prediction U1: on a small lattice, the readings of a walk with one uneven write equal, at every site and
   every later step, the readings of a walk with the corresponding even writes at the neighbours one step
   later, to rounding.

B. Every site turns its arrivals around differently. The rule in empty space is "what leaves is twice the mean
   minus what came". Which other turning rules are there, if all eight directions are treated alike? The eight
   links of a site split into four patterns that the symmetries of the cube do not mix: all equal (1),
   by direction (3), by two directions (3), by all three (1). A turning rule that treats the directions alike
   can only multiply each pattern by its own number, and for real amplitudes that keep the sum of squares the
   number is +1 or -1. So there are sixteen rules, eight up to an overall sign. The present one is
   (+1, -1, -1, -1): the mean passes, the rest bounces.
   (I ran this enumeration before writing a prediction, so B is exploration, not a test.)

## The run. `turning1030.py`

  uneven    the walk on the links (16^3 sites, periodic), one write at one site: even, and by direction;
            readings against the equivalent even writes
  turning   the eight turning rules: for each, the speed of each of the eight modes at long wavelength in four
            directions; which travel, and whether alike in all directions

## Results (`res_uneven.json`, `res_turning.json`)

uneven. U1 held: one step after an uneven write by direction, each neighbour reads exactly an eighth of what
arrived on its link (difference 0), and from then on the reading obeys the rule in time (5e-17). The sum of all
readings does not change. (My first check had the sign of the direction wrong; the walk was right.)
So a body that writes unevenly onto its links makes the same field, written one step later at the
neighbours. No second thing travels.

turning. The eight rules; the four signs are for the patterns all equal, by direction, by two directions, by
all three. Speeds are at long wavelength, in sites per step; 0 means the mode stays where it is.
  rule             travel   alike in all directions   speeds
  (+, -, -, -)     2        yes                        1, 1                 the present rule: the field
  (+, -, -, +)     4        yes                        1, 1, 1, 1           the field and one more of the same kind
  (+, +, +, -)     2        yes                        1, 1
  (+, +, +, +)     0        yes                        nothing travels (everything goes one link and back)
  (+, -, +, -)     8        no                         each mover keeps its own direction (0.04 to 1.64)
  (+, +, -, +)     6        no                         0.43, 0.82, 1.46 in an odd direction
  (+, +, -, -)     6        no                         0.31, 0.81, 1.12
  (+, -, +, +)     6        no                         0.43, 0.82, 1.46
Why (by hand, after the run). Going one link multiplies an amplitude by a phase that depends on the direction of
the link, and that mixes neighbouring patterns only: all equal with by direction, by direction with by two
directions, by two directions with by all three. Two neighbouring patterns that the turning rule treats alike
make a pair that travels. The first pair and the last pair travel alike in all directions; the middle pair does
not (its speed is 1 along an axis and 1.15 along a body diagonal). So:
- The eight links of a site can carry at most two things that travel alike in all directions, and both are of
  the field's kind: one number per site. The present rule carries one of them. The rule (+, -, -, +), which
  differs from the present one only in letting the pattern of all three pass, carries the second as well; that
  one changes sign at every step.
- No turning rule on the eight links carries anything with a direction (three numbers) or with two (five) that
  travels alike in all directions. This covers complex amplitudes too, since the argument is about which
  patterns are treated alike.

Summary of run 1030.
- What a body does at its own site cannot make a second travelling thing: uneven writing is ordinary writing
  one step later at the neighbours (exact).
- Whatever every site does, eight links carry at most two fields of the field's kind. A label (three numbers)
  and the trace-free stress (five) cannot travel on the eight links of one walk.
- By hand, not run: among the neighbours two steps away the patterns are richer. The six along the axes split
  into all equal (1), by direction (3) and two that tell the axes apart (2), which are the two diagonal stress
  parts; the twelve across faces contain the pattern by two directions and two more threes. So a direction
  and the two diagonal parts first appear as patterns of their own at distance two, where run 1029 found the
  diagonal stress (on squares). Whether anything there travels alike in all directions is the next probe.
