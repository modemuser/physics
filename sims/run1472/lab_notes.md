# Run 1472: a face that marks every arriving amount, normal to an axis and normal to a body diagonal

## Searched first
As runs 1470 and 1471, and: WAL-133 (run 1246: a wall on a line that marks every arriving amount and only adds,
put in by hand as an absorbing place; a body of turn 0.3 gets 0.087 of its squares sent back), MAT-122 (the
tower's slab rule, W put in), runs 1283 and 1441 (a slab where the flip angle changes sign binds particle and
doubler alike), `notes/nuts/second-read-fixed-order.json` (an exact symmetry carries particle to doubler at a
wall where the flip angle changes sign with the same size on both sides, also for walls off the axes; "still
open: ... a horizon that is not a flip angle (for instance one that marks)"), `notes/nuts/top-down-matter`
(the test asked for: a slab whose one face marks every arriving tick). Not found: any run of the walk in three
dimensions against a marking face, nor a face normal to a body diagonal that marks.

## Tested
The map's walk on a torus 72^3, turn mu = 0.3 everywhere. A slab 18 thick in u (u = z for the axis face, u =
x + y + z for the diagonal face; mod 72) in which every amount is taken off after every tick and counted (the
wall of WAL-133: put in by hand). A packet (width 5 a place, in amounts) starts 27 from both faces with mean
momentum +-0.35 along the normal, built on one branch of the law (phase a tick e^(-iE) "body", or e^(+iE)
"mirror branch") by projecting in momenta; the four spin and pair settings are run and summed, so the number is
the mean over the branch's two inner states. Read: the share of squares still on the net when the back-going
part has left the face and not yet reached the other one (the back share B), tick by tick. Eight cases a face:
order of thirds s = +-, branch w = +-, momentum sign.

## Predicted before (saved before the first run)
By the exact symmetries of run 1471, before any number:
- Pi Kj (keeps the step, sends a branch to the other, keeps the momentum, turns the slab inside out, which is
  the same slab): B(s, w, k) = B(s, -w, k) exactly.
- Pi alone (other order, momentum reversed): B(s, w, k) = B(-s, w, -k) exactly.
- Axis face, momentum along the axis: a mirror in a plane through the axis exchanges the two orders and keeps
  the packet (after the mean over inner states), so all eight B are equal.
- Diagonal face: no mirror of the net keeps the face and exchanges the orders, so two values are allowed,
  B(+) for s * sign(k) = + and B(-) for s * sign(k) = -. Prediction: they DIFFER, by a relative amount of the
  order of the momentum (guide: the cubic's 0.385 k; the sign not predicted). Read at one face: a body going
  into a face of one tetrahedron of body diagonals and its mirror branch going into the same face have back
  shares B(+) and B(-); at the opposite face they are exchanged; reversing the order exchanges them too.
- If B(+) = B(-) to rounding the prediction fails, and a marking face does not tell the branches apart even
  where the net allows it.

## Results (computed; `results.json`): NOT a clean answer, see Slips
- The exact relation that needs no geometry held to all eight printed digits: B(s, w, k) = B(-s, -w, -k) at
  every recorded tick (Kj alone; for instance 0.30403727 twice, 0.23467515 twice).
- On the diagonal the packet's speed along u depends on s * sign(k): 0.894 a tick for + and 1.257 for -
  (momentum 0.35 along the diagonal): the cubic at work.
- No plateau was reached in any case (the share still fell by 0.016 to 0.034 in the last five ticks), so no
  back share can be read. Numbers at tick 72 on the diagonal: 0.304 and 0.311 (s k = +), 0.235 and 0.232
  (s k = -); on the axis at tick 80: 0.258 and 0.261.

## Failed predictions
- "B(s, w, k) = B(s, -w, k) exactly" and "all eight equal on the axis" were NOT met (0.304 against 0.311;
  0.258 against 0.261). The cause is my set-up, not the symmetry: see Slips. Both were met exactly in run 1474.

## Slips
- The slab was one plane off the mirror-symmetric place (planes 0 to 17 with the packet at 45: 28 planes to one
  face, 27 to the other), so the inversion through the packet's centre did not carry the slab to itself.
- The box was too small and the packet too wide in momenta: the back-going part reached the other face before
  the arriving part was done. Too short a first version (45 ticks) was stopped and restarted at 72 and 80.
- The first version was also slow (a 2 x 2 product by matmul); replaced by explicit sums.
- For the axis only five of the eight cases were run.

## Limits
One box, one momentum, one width; no back share. Superseded by run 1474 for straight-on arrival.

## What it is and is not
A failed set-up that still confirms one exact relation and shows the two speeds. Not evidence about faces.
