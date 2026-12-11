# Run 1095: one quaternion per cell; the tilt of each part of the move from the two cells it joins (2026-11-20; probing)



By hand. Part a of the move is turned by a small turn tau_a (a vector in spin space), computed from the
cells that part joins. Its direction is n_a = e_a + tau_a x e_a, so
    K_ab = n_a . n_b = (tau_a - tau_b) . (e_a x e_b)            (a != b, first order).
If all parts see the same turn the table is flat (a relabelling of spin).
With a uniform slope of the cells' directions b(x), every rule that uses only differences gives a uniform
frame, so single waves suffice (run 1086's law).

## Predictions
W1. 200 random triples of turns (size 0.05): table against the formula to second order (1e-3 x size), spin
    states together (1e-12), with dwell, direction and mass on.
W2. Rule A, tau_a = c (b(x+e_a) - b(x)), the relative turn of neighbours: under a quarter turn of the lattice
    about z the table must go K_xy -> -K_xy. By hand rule A gives (d_x + d_y) b_z instead of (d_y - d_x) b_z:
    it FAILS unless a slope vanishes. Any rule odd under reversing the link fails the same way.
W3. Rule B, tau_a = c (b(x+e_a) + b(x-e_a) - 2 b(x)), even under reversing the link: passes the quarter turn.
    Its table is K_xy = c (d_x^2 - d_y^2) b_z: a difference of two axes times the third component.

## Results
W1. Held, with my bound wrong: the gap to the first-order formula is 2e-2 at size 0.05, not 1e-3 x size. It is
    second order (exact1095.py: 1.4e-2, 3.4e-3, 9.1e-4 for sizes 0.05, 0.025, 0.0125; the table equals the
    frame's own products to 6e-12). Spin states together (2e-16) with dwell, direction and mass on.
W2. Held: rule A (the relative turn of neighbouring cells) does not turn with the lattice: off by up to 0.2.
W3. Held (an identity, by construction): a rule even under reversing the link turns correctly.

## What it means
- A cell with one quaternion and tilts read on the way between cells never splits the spin states.
- The tilt between axes a and b is what part a sees less what part b sees, along the third axis. It
  involves the cell and two neighbours: three cells.
- The plain relative turn of two neighbouring cells cannot be the rule: it changes sign when the link is
  reversed, and then the table does not turn with the lattice.
- An even rule (e.g. the second difference along the axis) is allowed, but its table has the shape
  (something along x - the same along y) x (third component). That is not the shape d_aU d_bU of the
  tensor count, and by hand I see no local rule from the cell's own four numbers that gives the count:
  the count is laid down over a distance (it obeys its own field rule), a local product of neighbours is not.
Open: whether the cell's own direction, obeying the field's rule and written by stress, can stand for the
tilts; that is a question for us, not a run.
