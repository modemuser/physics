# Run 1112: the spin-dependent part of the table's turning (2026-11-20; probing)



Run 1111: a wave in the table turns the two spin states by amounts 5% apart (wave 64 cells long), 13% (32);
a wave in U turns them alike. Measured here without choosing spin states: the 2 x 2 block M that takes the
pair at k to the pair at k + q; its two singular values s1 >= s2; apart = (s1^2 - s2^2) / mean.

Why it matters which it is. A static, mirror-symmetric disturbance turns a spin-1/2 wave at first order by
f + i g sigma.n with f, g real, and then both spin states are turned alike (f^2 + g^2). "Apart" at first
order needs a part that is real beside f: a kind of coupling a field of U does not have.

## Predictions
S1. Apart is proportional to q (1, 2, 4 waves in 64 cells: doubling each time, within 30%).
S2. Lattice or body? Per unit of q, apart stays the same (within a factor 1.5) when the body's momentum is
    doubled or its mass halved: its length is the lattice's (a fraction of a cell), and it fades for long
    waves. (If instead it goes as 1/momentum or 1/mass, it is a coupling of spin to the table's slope with
    the body's own length, and stays in the continuum.)
S3. Which ingredient: the tilts carry it; the direction's size does not (it is a number, like U).
All three are guesses.

## Results (spin1112.py)
Apart = (s1^2 - s2^2)/mean, at 1, 2, 4 waves in 64 cells; base case momentum (2,3,3) x 2 pi/64, mass 0.3:
   whole table  0.0675, 0.1735, 0.361     (per unit of q: 0.69, 0.88, 0.92)
   U            0.0049, 0.0156, 0.0381    (0.05, 0.08, 0.10)
   one tilt     0.0002, 0.0006, 0.0025
   direction's size      1e-12
   direction's pointing  1e-10
   table, momentum doubled: per unit of q 1.22, 1.06, 0.64;  momentum halved: 0.72, 1.08, 1.22;
   table, mass halved: 0.63, 0.80, 0.83.
S1. Held roughly: proportional to q (x2.6, x2.1 per doubling).
S2. Held but for one figure: per unit of q it does not go as 1/momentum or 1/mass (0.69 base; 1.22 with the
    momentum doubled, 0.72 halved, 0.63 with the mass halved). Its length is of the order of one cell, not
    the body's. Doubling the momentum is outside my factor 1.5 (1.77).
S3. FAILED: no single ingredient carries it. One tilt: 0.02%. Size and pointing: nil to ten digits.

## Pairs (pairs1112.py): a wave in two ingredients at once, apart at 1 and 2 waves
   tilt + another tilt                 0.0004, 0.0019
   size + pointing                     7e-8, 1e-7
   tilt + pointing                     0.057, 0.189
   tilt - size/2 (their turnings add)  0.007, 0.027
   tilt + size/2 (their turnings nearly cancel: slopes +0.072 and -0.073)   0.206, 0.763

## What it is
Each ingredient by itself turns both spin states alike. Two that act at the same place in the step (two
tilts round the move; the direction's size and pointing round the dwell) do so together as well. A tilt
together with the direction does not: they act at different places in the step, and the pair of spin
states comes out of each turned slightly differently, by an amount proportional to q. When the two
turnings add, that is a small effect (0.7% at 64 cells); when they oppose and nearly cancel, what is left
is mostly this difference (21%).
The recipe is such a case: it shares the table between tilts and direction with opposite signs (run 1108:
+0.0075 against -0.019), so the net turning is a difference and the spin-dependent part looms large in it.
Its length is about one cell: it fades in proportion to the table's wave number.
Not shown: the algebra of the two different turnings of the spin pair; whether another choice of the
recipe's signs (run 1106: four patterns, differing threefold in how much goes to the tilts) makes the
parts add instead of oppose and so shrinks it.
