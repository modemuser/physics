# Run 1225: two bodies moving, with a field in time

**Searched first.** Run 1049 (18 Nov): two bodies at rest on the lattice joined to their field in time, older lattice step; gain towards each other, total momentum with the field to 1e-14, 50 steps. Not done: the body rule that needs no lattice with a field in time; following the approach; an irregular net.

**Tested.** Two packets with the turn that follows the clock, both writing into one field that moves by the rule in time; the field starts as the field at rest for them; both read the whole field. Gap between their middles against a0·t², a0 the pull on one from the other's field at rest alone. Control: one body alone.

**Predicted before.** They approach; early the gap closes as a0·t² says; a lone body stays put. Least sure of the size.

**Results.**
- Lattice: A and B move alike (−7.927 and +7.927 at tick 10; −4.268 and +4.263 at tick 60). Gap closed over a0·t²: 0.96, 1.05, 1.12, 1.19, 1.27, 1.37: right at the start, more as they near each other (the pull grows; the gap went from 16 to 8.5). Lone body moved 0.007 in 60 ticks. Off the line: nothing. Held.
- Liquid: they approach (gap 13.0 to 8.2 in 100 ticks) but not alike (A moved 1.4, B 3.2), ratio 1.8, 1.6, 1.1, 0.96, 0.82, off the line 1.4. And a lone body with its own field WANDERS: 0.42 in 50 ticks, 1.5 in 100. Not predicted. So on this net the two-body numbers are not clean: a body's own field pushes it.

**Reading (mine).** On the lattice every place is like every other, and momentum is kept (run 1049 exactly). A random net that stays as it is has no such sameness; a body can trade momentum with it. That fits the lone body wandering here and the growing lag in run 1224.

**Limits.** Narrow packets; 60 and 100 ticks; one random net; the source strength and the mass are picked to make the effect visible.
