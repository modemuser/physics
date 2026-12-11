# Run 1048: which turns do the body's steps make up? (2026-11-18, a count for the step back; not for the papers)

We have an octonion moved by an SU(2) thing; with one more number, a U(1), would we get to E6?
A count that can be made: take the generators of the things the body's step does, as 8 x 8 real matrices on
the octonion (multiplying from the left by i, j, k for the move, by l for the mass, by (0,i) for the dwell, by
(0,j), (0,k) for the two other directions; and "times i from the right", the phase of a wave), and close them
under taking commutators. The number of independent matrices at the end is the size of the group of turns
they generate.
Known sizes to compare with: SU(2) 3, U(1) 1, SU(4) 15, all turns of 8 numbers (SO(8)) 28, E6 78.
Predictions (from the fact that the seven flips anticommute, run 1044 D2):
C1. Move alone (i, j, k): 3.
C2. Move, mass, dwell (i, j, k, l, (0,i)): 15, and with the phase 16.
C3. All seven: 28, all turns of eight numbers; the phase is then already inside (still 28).

Results (`count1048.py`, `res_count.json`). (My first version did not scale the commutators and overflowed;
fixed before any number was read.)
   move alone (i, j, k)                 6     C1 failed: I said 3
   move and mass                       10
   move, mass, dwell                   15     C2 held
   ... and the phase                   16     C2 held
   all seven                           28     C3 held
   all seven and the phase             28     C3 held
   the phase commutes with i, j, k, l, (0,i) and not with (0,j), (0,k).
Why 6 and not 3: multiplying the octonion by a quaternion acts on its first half by w and on its second half
by conj(w); the two halves get their own SU(2) each. So the move makes up two SU(2)s, one per handed half.
Reading. 10, 15, 28 are the sizes of all turns of 5, 6 and 8 real numbers; 15 is also SU(4), and 16 = SU(4)
with a U(1): all the turns of four complex numbers, which is what the body's eight numbers are once "times i
from the right" is the imaginary unit. The U(1) is the phase of a wave; it is already there.
E6 has size 78. Nothing here reaches it. Textbook, not tested: E6 belongs to the octonions taken together with
the complex numbers, and it acts on 27 numbers (three octonions and three plain numbers), not on one octonion.
The model has a 27 (the links of two steps, run 1031); that is a coincidence of a number until shown otherwise.
