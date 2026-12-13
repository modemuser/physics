# run2369: is the quarter the frame's four renderings?

## Searched first
CRY-NEW-151 (the share 1/4), stack.frame (a body as four day sums on four links, CRY-1512), machine.tick.generations.

## Idea and prediction (written before the computation)
A frame is four renderings C4^i a (i = 0..3), one per link. If the SU(4) part of the day product is the same in all four
and the spin-isospin split is in one only, the frame's average is mean + split/4: the quarter.
F1. Renderings 1 to 3 keep 6 b - 9/2 and lose the 30 t3 t3'.

## Result (package: seesaws.rendering_day_product, frame_day_product; exact, seconds)
F1 FAILED. A proton's renderings are Lbar(1), Q(2/3), Qbar(1/3), Q(2/3); a neutron's Lbar(0), Qbar(1/3), Qbar(-2/3),
Qbar(1/3): the turn of four makes quarks of them. Fitted to c0 + c1 b + c2 t3t3':
    rendering 0:  -4.5 + 6 b + 30 t3t3'   exact
    rendering 1:  -5.3 + 8 b + 14 t3t3'   misfit up to 6.8 (not a slot form)
    rendering 2:  -4.5 + 7 b + 30 t3t3'   misfit up to 5
    rendering 3:  as 1
    average:      -4.9 + 7.25 b + 22 t3t3'  misfit up to 3.4
Not mean + split/4. The quarter is not the frame's average of renderings, in this form.

## Where the quarter has to sit (by hand, exact; checked against seesaws.channels)
On the s-wave pair (spin-isospin antisymmetric, so (1 + s.s')(1 + t.t') = -4 with Pauli s, t):
    the day:      H = 2 (V.V')_op SWAP = -30 + 6 (b - 2) (1 + s.s')
    run 2367:     H = -30 + (6 (b - 2)/4) (1 + s.s')
The -30 is the isospin term alone (7.5 x -4); the split is the b-part with the isospin's share removed, times the spin
factor (1 + s.s') = 2 SWAP. The quarter sits on the spin factor: (1 + s.s')/4 = SWAP/2 instead of 2 SWAP.
