# Run 1043: the two unused directions of the octonion, jl and kl (2026-11-18, probe; box W43)

In run 1042 the momentum sat in i, j, k, the mass in l, the dwell in il; jl and kl
were not used.

Worked out before the run. A wave of the body with momentum p is (P, M) times e^{i p.n} from the right (the i of
the quaternions, `Dirac3.pw`). Multiplying by (0, d) gives (-M conj(d), P d). For d = 1 or i the factor
e^{i p.n} passes through: same momentum. For d = j or k it does not pass: e^{i p.n} j = j e^{-i p.n}. So a flip
along jl or kl sends the momentum p to -p. The single 8 x 8 matrix of run 1042 is then not enough: the step
acts on the pair of waves at p and -p, 16 numbers. At -p the move is w(-p), whose real part is ccc - sss: the
mirror image's. So these flips join the body to its mirror image.

Predictions.
N1. The flips along l, il, jl, kl all anticommute with each other and square to -1; "times i from the right"
    (the phase of a wave) commutes with those along l and il and anticommutes with those along jl and kl. (1e-15)
N2. A flip by the angle a along jl, the same at every step, nothing else: on the pair (p, -p) the phases are
    not the body's. Guess: cos E = cos(a) ccc, the law of the field with a mass, since that is the mean of the
    body and its mirror image (run 1036). I am not sure; I list what comes out against cos(a)(ccc +- sss),
    cos(a) ccc and cos(a) sqrt(ccc^2 + sss^2).
N3. With the mass along l and a steady flip along jl as well, guess: cos E = q0 x (the same law as in N2),
    q0 the real part of Q.

Results (`unused1043.py`, `fit1043.py`, `law1043.py`).
N1 held exactly: the four flips square to -1 and anticommute; "times i from the right" commutes with the flips
   along l and il and anticommutes with those along jl and kl.
N2 failed: none of my four candidate laws is among the phases (misses of about 1).
N3 failed in the same way.
What comes out (found by fitting, then tested; not predicted). On the pair of waves at p and -p there are two
phases, each eight times. For any unit Q = q0 + ql l + qi il + qj jl + qk kl, the same at every step:
      cos E = q0 ccc +- sqrt( q0^2 sss^2 + (qj^2 + qk^2) (1 - cos 2px cos 2py cos 2pz) / 2 )
to 8e-16 in six combinations (jl alone, kl alone, both, with l, with il, all four), 300 momenta and angles each.
cos 2px cos 2py cos 2pz is the dot product of the move at p and the move at -p as unit quaternions (3e-16).
- Without jl and kl: cos E = q0 (ccc +- sss), the body at p and its mirror image at -p, side by side.
- A flip by a along jl alone, along a lattice axis: E = |p - a| and p + a exactly (0.2 and 0.6 at p = 0.2;
  0 and 0.8 at p = 0.4, for a = 0.4). So it is not a mass: the thing still moves at the speed of light, and
  the phase per step is moved down by a for one of the two and up by a for the other. At rest E = a.
- Off the axes the two are pushed apart as well (body diagonal, |p| = 0.4: 0.0846 and 0.7914).
- l and il enter only through q0.

Summary. The four directions l, il, jl, kl are two pairs. l and il keep the momentum of a wave and are masses
(one step: cos E = q0 (ccc + sss)). jl and kl turn the momentum round, p to -p, and join the body to its mirror
image; alone they do not give a mass but move the phase per step up for one and down for the other. The phase
of a wave ("times i from the right") is what tells the pairs apart: it commutes with the first pair and
anticommutes with the second. Nothing proven in Lean in this run; the 16 x 16 form was not checked against a
run on a lattice. Predictions: N1 held; N2, N3 failed.

Added 18 Nov: `lattice_check1043.py` (written by the referee of the hostile read, copied here and run by me):
the 16 x 16 form against the walk built from the Lean definitions on a periodic 9^3 lattice.
