# Run 1040: the tetrahedra as a quaternion (2026-11-18, probe; boxes W39, W43)

Nearly everywhere tetrahedra popped up they were a quaternion. Does that help?
Two places to look, worked out before the run.
(a) The links themselves. Write the link e = (e_x, e_y, e_z) as the quaternion q_e = (1 + e_x i + e_y j + e_z k)/2.
    It has length one and is a third of a turn about the link's own direction.
(b) The three flips found so far on the link amplitudes: the twist X (the sign of the four; the angle beta
    between the fours is a flip about it), the hop A (the mass of run 1039 is a flip about it), and the hop
    with the sign of its four, X A (the dwell). Since X A = -A X and both square to one, iX, iA and XA all
    square to -1 and anticommute.

Predictions.
Q1. The eight q_e and their negatives, with +-1, +-i, +-j, +-k, are closed under multiplication: 24 elements.
    Going back along a link is the inverse, q_{-e} = q_e^{-1}. The two fours are two classes: turning one
    link of a four by any of the 24 gives a link of the same four, never of the other.
Q2. iX, iA, XA are the three units of a quaternion on the link amplitudes, at every momentum: squares -1,
    products in a circle, to 1e-15. So "mass, dwell, angle between the fours" are flips about the three axes
    of one quaternion, and a step is the move times one unit quaternion Q = q0 + qX (-iX) + qA (-iA) + qK (XA).
Q3. On "each four by itself", step = A Gamma Q for any unit Q. Guess, from the three cases known:
    sin^2 E = (q0^2 + qX^2) sin^2(nu0) + qA^2, to 1e-13. (qX alone does nothing: it undoes itself every second
    step. qA alone: mass. qA and qK: the adopted law, as in `step_one_flip`, cos Omega = cos theta cos mu = q0.)
Q4. The body's move is three moves along one axis each with a third of a turn about (1,1,1) between them:
    W(p) = M(p_x) q M(p_y) q M(p_z) q up to a fixed turn, with M(a) = cos a - i sin a sigma_z or the like, q the
    third of a turn. The mirror image has the turn the other way. I look for the exact form in the run.

Results (`quat1040.py`, `res_quat.json`). All four held.
Q1: 24 elements, closed; q_e q_{-e} = 1 and q_e^3 = -1 exactly; turning a link by any of the 24 stays in its
    four (classes of size 4). So the eight links are the eight thirds of a turn in the group of the 24 unit
    quaternions with whole and half coordinates, going back is the inverse, and a four is one class.
Q2: 2e-16 at 300 momenta. The signs: (iX)(iA) = -XA, (iA)(XA) = -iX, (XA)(iX) = -iA.
Q3: 2.8e-16 for 300 random unit Q and momenta; sizes kept (2e-15). sin^2 E = (q0^2 + qX^2) sin^2 nu0 + qA^2.
Q4: the exact forms found:
      body:    W(p) = - [M_x(p_x) q] [M_x(p_y) q] [M_x(p_z) q],  M_x(a) = cos a - i sin a sigma_x,
               q = (1 - i(sigma_x + sigma_y + sigma_z))/2, the link (1,1,1) as a third of a turn   (2.5e-16)
      mirror:  - [M_z(p_z) q^-1] [M_z(p_y) q^-1] [M_z(p_x) q^-1]                                      (2.3e-16)
    q takes sigma_x to sigma_y to sigma_z to sigma_x exactly.

Proven after the run: `Kinds.quaternion_step` (V - V^{-1} = (q0 + i qX X)(W0 - W0^{-1}) - 2i qA A Gamma A; the
part along X A drops out) and `Kinds.quaternion_law` (its square is (q0^2 + qX^2)(W0 - W0^{-1})^2 - 4 qA^2).

Summary.
- Yes, it helps. On the link amplitudes the twist (sign of the four), the hop, and the hop with the sign of
  its four are the three units of one quaternion. A step is the move times one unit quaternion Q, and the law
  is sin^2 E = (q0^2 + qX^2) sin^2(nu0) + qA^2: the part of Q along the hop is the mass; the part along the hop
  with the sign of its four is the ruler (it takes from q0^2 + qX^2 and so slows everything); the part along
  the twist does nothing to the law on this rule. The halves of run 1039 were one way of writing Q
  (half, dwell, half = the quaternion (cos theta cos mu, 0, cos theta sin mu, sin theta)): box W39's halves.
- The eight links are themselves quaternions, thirds of a turn about their own direction; the two fours are
  the two classes of such turns; going back is the inverse.
- The body's spin: its move is three moves along one axis with a third of a turn about the body diagonal
  after each; the mirror image turns the other way. So the handedness of the body is the sense of that turn.
- Not done: whether the turn q of the body's move and the link quaternions q_e are one structure (the body's
  move as a rule on quaternion-valued links); the source.
