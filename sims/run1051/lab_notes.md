# Run 1051: the octonion put to work: what one octonion per site can and cannot do (2026-11-18, probe)

Put the octonions to work; show what can be shown exactly; map where it fails and what cannot be done
with the octonion alone (frame dragging?). Is every cell an octonion linked to its neighbours? Is this a tensor?

Worked out before the run.
(a) Every site holds one octonion (the body's two quaternions). A wave is psi e^{J p.n}, J the phase ("times i
    from the right" = minus the flips along (0,j) and (0,k), run 1050). The move in momentum space is
    multiplying by w = q_x q_y q_z, q_a = cos p_a - sin p_a u_a with u_a = i, j, k. Coming from the neighbour
    at -e a wave picks up e^{-J p.e}. So on the lattice the move should be
        new psi(x) = sum over the eight e of  P_x(e_x) P_y(e_y) P_z(e_z) psi(x - e),
        P_a(+-) = (1 +- M_a)/2,   M_a = (flip along u_a)(flip along (0,j))(flip along (0,k)) up to a sign,
    each M_a a mirror (it squares to one) made of three of the seven flips: the octonion of a neighbour passes
    three mirrors, one for each axis.
(b) What can be read off one octonion at a site: quantities quadratic in its eight numbers. A turn T
    (antisymmetric) gives psi.T psi = 0; a mirror made of three flips gives a number. There are 35 triples of the
    seven flips, and with the size that is 36, the number of independent quadratic quantities of eight numbers.
(c) A physicist calls eight real numbers that turn like this a spinor (four complex numbers), not a tensor.
    Tensors are what is read off it: the size is a scalar, the three M_a give a vector (which way it is going).
    The field U is one number per site. General relativity's field has ten.
(d) Dragging adds (flow x momentum) to the phase per step, for light too. A turn at a site does not know the
    size of the momentum: for light, the wave at a site is the same octonion for p and for 2p along one
    direction. So no turn at a site can drag light. (Argument for long waves; the run scans all 28 turns.)

Predictions.
K1. The move in momentum space, multiplying by w(p), equals the sum over e of the three mirrors' projectors
    times e^{-J p.e}, to 1e-14, with one choice of sign for M_a.
K2. The 35 triple products of flips are symmetric and, with the identity, span all 36 symmetric 8 x 8 matrices.
K3. For a wave of the body, psi.M_z psi over its size equals its speed along z, dE/dp_z, to 1e-9, at any mass
    (the last factor of the move); for x and y not exactly, because the move takes the axes in order. For
    light along an axis: +-1.
K4. Scan: for each of the 28 turns T (the seven flips and their 21 products), add a small turn eps T after
    every step and take the change of the phase per step of light with momentum p along +x and -x, for
    p = 0.02, 0.05, 0.1 (first order; the two spin states give two values). None changes it in proportion to
    p with opposite signs for the two senses, the same for both spins. What they do: nothing, a mass (same
    sign both senses, there at p -> 0), or a shift of momentum (opposite signs, same size at every p).

Results (`work1051.py`, `res_work.json`).
K1 failed as written, holds corrected. With the mirrors in the order x, y, z on the whole octonion: miss 1.9.
   The two quaternions of the body take the axes in opposite orders: x, y, z on the first and z, y, x on the
   second. With that: 5e-16. M_a = (flip along u_a)(flip along (0,j))(flip along (0,k)), M_a M_a = 1. The
   mirror that tells the two quaternions apart is itself three flips: -(flip i)(flip j)(flip k). So:
       new psi(x) = sum over e of [first half: P_x P_y P_z; second half: P_z P_y P_x] psi(x - e).
   (My first run also had a bug in picking out the waves; fixed before any of K3, K4 was read.)
K2 held: 35 triples, all symmetric, and with the identity they span all 36.
K3 failed as written. Light along an axis: +1, 0, 0 (held). Light at p = (0.2, 0.3, 0.1): M_x gives 0.4595 and
   M_z 0.1007, the speeds; M_y gives 0.8824 where the speed is 0.7736. With mass 0.3 the two spin states give
   different values (x: 0.138 and 0.549), and their mean is the speed for x and z (0.3435, 0.0753) and not
   for y (0.660 against 0.578). So the first and the last axis of the move read the speed, the middle one does
   not; I had said only the last, and exactly for each state.
K4 held. Of the 28 turns, added a little after every step, for light along +x and -x:
       the flip along i:                 -1 / +1 at every momentum: a shift of momentum
       (0,j) x (0,k), the phase:         +1 / +1: the same for both senses (it moves the phase per step)
       six turns:                        nothing in the mean, the two spin states apart by 1
       the other twenty:                 nothing
   None changes the phase in proportion to the momentum. No turn at a site drags light.

Summary: what one octonion per site does, and does not.
- Every site holds one octonion and is linked to its eight neighbours: a neighbour's octonion passes three
  mirrors, one per axis, each made of three of the seven flips; the two halves of the octonion take the axes
  in opposite orders. All of this is made of the seven flips and nothing else.
- Read off one octonion: 36 numbers, its size and 35 mirrors of three flips. Among them which way it is going
  (along the first and last axis of the move exactly, in the mean over spin).
- It is a spinor in the physicists' sense (eight real, four complex numbers), not a tensor. What is read off
  it are tensors: a size, a direction.
- It cannot drag: no turn at a site adds (flow x momentum), for light. That needs something between sites,
  on the links: the offset of the step count of runs 1045 to 1047.
- Nothing in Lean from this run.
