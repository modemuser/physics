# Run 1473: a face with an arrow (it takes only what arrives from one side), normal to an axis

## Searched first
As runs 1470 to 1472, and run 1330 (UNCHECKED, read, not redone: an emptied plane keeps the whole unmarked face,
particle and doubler alike on an axis face; "an emptied plane has no arrow of its own"). P4 in `PREMISES.md`
(the wall only adds, said from one side). Not found: a face on the walk that takes arrivals from one side only.

## Tested
The map's walk on a ring of 40 planes in z with plane waves (kx, ky) along the face, turn 0.3 everywhere. The
face is a cut link, put in by hand (new here, a stand-in for a one-way horizon, not the model's own tick):
- face UP: every amount that hops from plane z0 - 1 up to plane z0 is taken off (both χ of the pair);
- face DOWN: every amount that hops from z0 down to z0 - 1 is taken off;
- BOTH: both (run 1330's emptied plane in spirit).
M is the tick with the cut. Read: (i) the eigenvalues of M (how fast modes are lost, and with which phase a
tick); (ii) the share left after T = 20, 60 ticks of a body spread evenly over one branch of the uncut law
(body: phase e^(-iE), mirror branch: e^(+iE)): S_w(T) = Tr(P_w M^T' M^T)/Tr(P_w); at in-plane momenta
(0.3, 0.2), (-0.3, 0.2), (0.3, -0.2), (0.3, 0), (0, 0) and at the doubler image (kx + pi/2, pi/2 - ky) of the first.

## Predicted before (saved before the first run)
By hand (the swap of the pair's two χ carries the cut-up move to the adjoint of the cut-down move):
1. eigenvalues of M_down = complex conjugates of those of M_up, exactly. So flipping the face's arrow exchanges
   the two branches' roles.
2. From Pi Kj (run 1471): S_w(up, q) = S_(-w)(down, q) exactly.
3. From a half turn about the y axis (keeps the order, turns the arrow over, kx to -kx):
   S_w(up, (kx, ky)) = S_w(down, (-kx, ky)). With 2: S_+(up, q) - S_-(up, q) is odd in kx (and likewise in ky):
   nought at q = (0, 0) and at (0.3, 0).
4. At q = (0.3, 0.2) the two branches DIFFER under a one-way face (guide: the cubic -2xyz ties the sign of
   kx ky to the direction along z, and the face takes one direction along z); the difference flips with the
   arrow (by 2) and with the sign of kx (by 3); under BOTH it is nought. Size not predicted.
5. Particle and doubler image alike under every face (the carrying map of the hostile read does not touch z).
If 4 fails (difference nought to rounding) a one-way axis face tells nothing apart at all.

## Results (computed; `results.json`; ring of 40 planes, turn 0.3, cut at plane 20)
1. Eigenvalues of M_down = conjugates of those of M_up at all six in-plane momenta (set distance 1e-8 to 3e-8,
   the accuracy of eigenvalues of a matrix that is not normal). As predicted.
2, 3. S_w(up) = S_(-w)(down) and S_w(up, (kx, ky)) = S_w(down, (-kx, ky)): met (to 1e-16), but see 4.
4. FAILED. The share left of a body spread evenly over a branch is the SAME for the body and its mirror branch
   under a one-way face, to 1e-16, at every momentum tried, for both arrows and for both: at (0.3, 0.2):
   0.8054 after 20 ticks and 0.5446 after 60 under either one-way face; 0.6680 and 0.2092 with both cut. The
   eigenvalues do tell the branches apart where kx ky is not nought (the set of eigenvalues of M_up differs
   from its conjugate by 0.026 at (0.3, 0.2), (-0.3, 0.2), (0.3, -0.2) and by 2e-8, 5e-9 at (0.3, 0), (0, 0)),
   but the evenly spread share does not see it. The longest-lived mode has the same size on both sides of the
   real axis (0.99989 both).
5. Particle and doubler image alike: every number at (0.3 + pi/2, pi/2 - 0.2) equals that at (0.3, 0.2) to
   1e-14. As predicted.

## Failed predictions
- 4, as above. I do not have the reason why the evenly spread share is exactly alike; it looks exact, so there
  is a symmetry or a trace identity I did not find. Not chased.

## Slips
- `branch()` computes an eigen-decomposition it does not use (harmless).
- Prediction 3 was checked only through the shares, which turned out blind; the eigenvalue form of 3 (the
  spectrum at -kx is the conjugate of that at kx) follows from 1 and was not printed separately.

## Limits
One ring, one turn, one cut plane, six momenta, 20 and 60 ticks; the evenly spread body is one particular
ensemble (every plane, every momentum across the face, every inner state alike); a packet arriving from one
side was not run here. The cut link is put in by hand and is new: it is not the model's tick.

## What it is and is not
A one-way face normal to an axis, in the simplest form I could write. It shows that flipping the face's arrow
exchanges the roles of the two branches exactly (1), and that for an evenly spread body nothing is picked.
