# Run 1042: the body of paper II as one octonion (2026-11-18, probe; boxes W39, W43)

Quaternions worked; it feels as if one more dimension is needed. Octonions? Do they put the step and the
angle from two into one?

Worked out before the run. The body of paper II is a pair of quaternions (P, M) (`Dirac3.lean`, `Dwell.lean`):
eight real numbers. A pair of quaternions with the product
      (a, b)(c, d) = (a c - d conj(b),  conj(a) d + c b)
is an octonion (one of the usual ways of doubling the quaternions). With it, by the formula:
  the move      (P, M) -> (w P, conj(w) M)          is multiplying from the left by the quaternion w = (w, 0);
  the mass flip (P, M) -> (cP - sM, sP + cM)        is multiplying from the left by cos + sin l, l = (0, 1);
  the dwell flip (P, M) -> (cP + sM i, cM + sP i)   is multiplying from the left by cos + sin (0, i).
So the momentum sits in i, j, k, the mass in l, the dwell in il; jl and kl are not used.

Predictions.
O1. The product above is the octonions: the size of a product is the product of the sizes, x(xy) = (xx)y,
    and (xy)z differs from x(yz), on random elements (1e-13).
O2. `mvE`, `flE`, `dwE` of `Dwell.lean` are the left multiplications named above, as 8 x 8 matrices, to 1e-15.
O3. Half the mass flip, the dwell flip, half the mass flip is one multiplication, by the octonion
    Q = cos(theta) cos(mu) + cos(theta) sin(mu) l + sin(theta) (0, i), to 1e-15. (For octonions
    a(b(a x)) = (aba) x always holds; this is `step_one_flip`.)
O4. The whole step = multiply by w, then by Q. Is it one multiplication, by Q w? Guess: not exactly (octonions
    do not associate), but without dwell the law is the same: cos E = the real part of Q w = cos(mu) (ccc + sss).
    I record the difference, and whether the two steps with +theta and -theta are one multiplication.

Results (`octo1042.py`, `more1042.py`).
O1 held: sizes multiply (3e-15); x(xy) = (xx)y (1e-14); (xy)z and x(yz) differ (it does not associate).
O2 held exactly (0): the move, the mass flip and the dwell flip are left multiplications by (w, 0),
   cos + sin l, cos + sin (0, i). Proven: `Kinds.move_is_omul`, `flip_is_omul`, `dwell_is_omul`.
O3 held: 2e-16.
O4: as I guessed the step is not the one multiplication by Q w (differences up to 1.8). But its law is: all
   eight phases of one step are +-arccos(Re(Q w)), with the dwell too (4e-16). Re(Q w) = cos(theta) cos(mu)
   (ccc + sss). Not predicted, found in the follow-up:
   - for any two unit octonions a, b the map "multiply by b, then by a" has all its phases at
     +-arccos(Re(ab)) (9e-16 on 300 random pairs). My note in the script that this would fail in general
     was wrong.
   - two steps with +theta and -theta: cos 2E = Re(Q-(w(Q+ w))) (6e-16), and that is the proven law
     sin E = cos(theta) sin E0. The two steps are not one multiplication either (2.0).

Summary. The body of paper II is one octonion (its pair of quaternions). The move, the mass flip and the dwell
flip are multiplications by unit octonions: the momentum in i, j, k, the mass in l, the dwell in il. The three
flips are one multiplication, by Q = cos(theta) cos(mu) + cos(theta) sin(mu) l + sin(theta) il. The law of a
step is the real part of one octonion: cos E = Re(Q w). So the step and the angles are in one object for the
law; as a map the step stays two multiplications, one after the other, because octonions do not associate.
jl and kl are not used. Not done: the lattice form (the move as shifts) in this language; whether the two
unused directions, or multiplying from the right, give the things of runs 1037 to 1040 (the twist, the ruler
without +theta and -theta in turn); the source.
