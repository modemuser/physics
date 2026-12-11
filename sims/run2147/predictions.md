# run2147: predictions, written BEFORE the scripts were written or run (7 Dec)

## The coordinator's (verbatim)
"The 26 pure roots do move under the full hop, on the same growing line as everything else. Seen from one source,
another recedes in proportion to its separation, at ln 1.2612 = 0.232 a tick. The centre is not visible from inside."

## Mine (by hand, from CRY-1206, CRY-1577, CRY-1815 and the characteristic polynomial (x^2+x+1)(x^10-x^8-x^5-x^2+1))
Q3
P1. All 28 pure roots at x = 0 have c_+ != 0 and end on the one growing line (the 26 move). Reason: W_12 has distinct
    eigenvalues; the Salem factor is irreducible over Q, so an INTEGER vector has c_+ = 0 only if it lies in the rational
    plane ker(W_12^2 + W_12 + 1) (rank 2). A root at x = 0 is not in it (CRY-1436/1508 say c_+ != 0 for all 240).
P2. The only integer (a, x) that never grow are that rank-2 plane (an A2-type lattice, period 3 under W_12, 12 in the
    turning frame). I expect it to hold NO state whose E8 part is a root, at any pixel (CRY-1577: it is 3/4 in E8, 1/4
    on the links, so its shortest vectors have E8 norm 3/2 x something, not 2). Not sure; the run decides.
P3. Over the reals the non-growing set is the hyperplane <v, v_-> = 0 (11 dim); bounded both ways in time: the 10-dim
    positive subspace orthogonal to v_+ and v_-. Nothing in it travels at a constant speed: bounded, quasi-periodic
    (four irrational angles and a third of a turn). So no chronon travels steadily without growing.
P4. The growing line is one line for every root and start: null for E12's form, time-like for M's form (link part
    (1, rho, rho^2, rho^3), q < 0); in the turning frame it visits four directions (P^t).
P5. Pure tones differ from the rest only in that c_+ = <a, k> (CRY-1760: a rho-weighted sum of the thirty bits) has a
    closed form with few terms: period 2 -> proportional to 1/(rho + 1); period 3 -> a ratio with rho^2 + rho + 1; period 5
    -> with rho^4 + ... + 1. I do NOT expect them to be extremal in |c_+| or to stay roots markedly longer. Guess: the
    period-2 pair has a large |c_+| (its bit is on every tick), the period-5 ones small.
Q5
P6. d(t) = M_t d(0) exactly (linear). d(t) -> c_+(d(0)) rho^t P^t v_+ + bounded: every separation ends on ONE line, with
    size c_+(d(0)) = <d(0), v_->/<v_+, v_->: proportional to ONE linear functional of the initial separation, not to its
    length. For same-root sources, c_+ = <dx, u_->_M / <v_+,v_->, u_- = (1, 1/rho, 1/rho^2, 1/rho^3), time-like: the
    non-receding pixel separations (real) are the 3-dim space-like hyperplane M-orthogonal to u_-; no integer pixel
    separation is in it (prediction: every nonzero integer dx recedes).
    So the coordinator's "in proportion to its separation" holds only in the sense "velocity = (rho - 1) x the present
    separation along the line"; it FAILS as "proportional to initial distance in every direction".
P7. The E12 interval <d, d> between two sources is constant for ever (isometry): the stretch moves no invariant
    distance (the spine's 'the stretch is not an expansion'); what grows are the coordinates along a null line.
P8. Centre: from position differences alone the origin cannot be found (v_A(0) drops out of every difference). But a
    source that can read its own E8 part can: a.a = 2 - q(x), and the first four hops give x itself. So "the centre is
    not visible from inside" holds for differences of positions, fails if the root on the pixel is read.
P9. A ball of sources around A becomes a needle: one growing axis, one shrinking, the rest bounded; not isotropic. On
    the plate (layout (i)) a square spiral / one line in the fixed frame.
P10. Per day rho^30 ~ 1.06e3; four ticks rho^4 = 2.530; in the frame turned back by P^t growth is steady along a fixed
    line; the bounded part has no period (quasi-periodic); the A2 part has period 3 (12 with the links' turn).
