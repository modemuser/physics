# Run 1037: is the body's spin a rule of the kind "these pass, the rest bounce"? (2026-11-18, probe)

Probe spin; and the centre of the tetrahedron was a special place in the tower ("its middle is the now",
the mind tower tab: the pivot inside the slab) - maybe that is where the angle sits.

Where the angle sits, from what is already proven (no run needed). The eight links of a site are two fours, the
corners of two tetrahedra, and the site is the centre of both. Going back along a link (e -> -e) changes the
four. So for something moving along a link of one four, the other four are the corners it can have come from
and its own four the corners it can go to: one tetrahedron is its past, the other its future, the site between
them. To pass is to go from the one to the other; to bounce is to go back into the tetrahedron it came from.
The angle of `mass_law` is the phase on what bounces, and it is applied at the site. So in our lattice the
angle sits at the common centre of the two tetrahedra. (The tower's tetrahedron is organism and world, each
with past and future; ours has only the past and future part. I do not claim they are the same thing.)

Worked out before the run. Paper II's body moves by W(p) = sum over the links of e^{-ip.e} A_e, with
A_e = P_x(e_x) P_y(e_y) P_z(e_z), a product of three spin projectors. Such a product has rank one:
A_e = |x e_x> g_e <z e_z|. So what goes along a link is one number, <z e_z|psi>, and the move of the two-part
body is a walk of one number on each of the eight links with the turning matrix C_{e e'} = <z e_z|x e'_x> g_{e'}.
Since the A_e add up to one, C C = C.

Predictions.
S1. C is a projector of rank 2 with (1 + i chi)/4 on its diagonal (chi = e_x e_y e_z), so it is not Hermitian;
    the two non-zero eigenvalues of diag(e^{-ip.e}) C are those of W(p), to 1e-13.
S2. Counted from the other end, R C R is the complex conjugate of C (the mirror image's turning matrix). Guess:
    C and its conjugate are apart, C conj(C) = 0, and C + conj(C) is a Hermitian projector of rank 4.
S3. Guess: the rule "C + conj(C) passes, the rest bounces with phase D", in the step of run 1036, has
    travelling phases D/2 +- E with cos E = cos(D/2) (ccc + sss) and cos(D/2) (ccc - sss): paper II's body and
    its mirror image, with mass D/2. If S2 fails I try the nearest rules and say which.

Results, first part (`spin1037.py`, `res_spin.json`).
S1 held but for my check of the eigenvalues, which had the phases on the wrong side of C (fixed in `twist1037.py`):
   every A_e has rank one (second singular value 0), C C = C to 1e-16, rank 2, diagonal (1 + i chi)/4 to 1e-16,
   and C is not Hermitian (largest difference 0.71). The rows of C repeat: what a link carries is the body's
   spin part along z, the same number on the four links with one e_z.
S2 failed. R C R is not conj(C) (0.71), C conj(C) is not zero (0.35), C + conj(C) is not a projector and has
   rank 2: the two ranges are the same two-dimensional space.
S3 failed for every rule I tried (C, C + conj C, the Hermitian part of C, the span of the ranges; both forms
   of the step): misses of 0.7 to 1.4, and only the last keeps the size of the amplitudes.

Why, worked through after the run. For a rule "the patterns P pass, the rest bounce" (P Hermitian, T = go a
link and be counted from the other end), `mass_law` and a line of algebra give: the travelling phases are
cos nu = eigenvalues of P T P on what passes. Write r_e for the part of link e in what passes. Then
P T P = sum over e of e^{ip.e} r_e r_{-e}^dagger. The body's law ccc + sss is sum of e^{ip.e} (1 + i chi_e)/8.
So one needs r_e r_{-e}^dagger = (1 + i chi_e)/8 on what passes, k dimensions say. The sizes do not allow it:
the right side has trace norm k sqrt2 / 8 for each link, sqrt2 k in all, and the left side at most
sum |r_e| |r_{-e}| <= sum |r_e|^2 = k. This holds for any number of numbers on a link. The weights 1 +- i chi
of the body have size sqrt2, and a rule of this kind has only phases to give.
What is allowed: a phase between the two fours. Pattern v_e = e^{-i beta chi_e / 2} / sqrt8 (the field's
pattern, with the two fours turned against each other by the angle beta).

Predictions, second part (`twist1037.py`).
T1. The corrected check of S1: eigenvalues of C diag(e^{-ip.e}) are those of W(p) and six zeros, to 1e-13.
T2. The rule "the pattern v passes, the rest bounce with phase D": two travelling phases D/2 +- E with
    cos E = cos(D/2) (cos(beta) ccc + sin(beta) sss), to 1e-13, for all beta and D. At rest E = beta for D = 0:
    the angle between the fours is a mass too. At beta = pi/4 it is the body's law with the mass pi/4 built in:
    cos E = cos(pi/4) (ccc + sss); at beta = -pi/4 the mirror image's.
T3. The bound: over random Hermitian P of rank 1 to 4 (one number per link) and rank 2 and 4 with two numbers
    per link, the largest overlap of P T P with the body's law, sum over e of |trace of r_e r_{-e}^dagger
    against (1 + i chi_e)|, never exceeds k sqrt2 ... that is, the coefficient that would have to be 1 is at
    most 1/sqrt2. (A check of the hand argument, not a proof.)

Results, second part (`twist1037.py`, `res_twist.json`).
T1 held: the body's move is a walk of one number per link; its eigenvalues are W(p)'s and six zeros (3e-15).
T2 held: 1e-15 for six angles beta, three phases D and 100 momenta; the amplitudes keep their size (2e-15).
   At rest and D = 0 the travelling phases are +-beta. At beta = pi/4, |p| = 0.5 on a body diagonal: 0.877304,
   the body of mass pi/4 the same, its mirror image 0.919022.
T3 held: over 4000 random choices each, the share of the body's law in P T P is at most 0.65 (one pattern),
   0.59, 0.43, 0.33 (2, 3, 4 patterns), 0.42, 0.28, 0.16 (two numbers per link); the bound is 0.7071 and the
   twisted pattern at beta = pi/4 reaches it.

Summary of run 1037.
- Where the angle sits: at the site, the common centre of the two tetrahedra of links; for something on a link
  one tetrahedron is where it can have come from and the other where it can go. The phase of `mass_law` is on
  what goes back into the tetrahedron it came from.
- A second place for an angle: between the two fours. The field's pattern with the fours turned against each
  other by beta has cos E = cos(D/2) (cos(beta) ccc + sin(beta) sss), exact (`Kinds.pass_part`,
  `Kinds.twist_law`, with `mass_law`). At rest E = beta: this angle is a mass as well, and it makes the law
  handed. beta = 0 is the field; beta = pi/4 is paper II's body with the mass pi/4, law only, no spin.
- The body's spin is not a rule of the kind "these pass, the rest bounce". Its move is a walk of one number per
  link (the spin part along z goes out, the part along x comes in): a pattern passes and the rest is dropped,
  not bounced, and what is read and what is written are different patterns (C is a projector, not Hermitian).
  A rule with bouncing can have the body's law only for masses of pi/4 and more: the weights 1 +- i chi have
  size sqrt2 and a rule has only phases (by hand, checked on random rules).
- Predictions: S1, T1, T2, T3 held; S2 and S3 (my guesses that the body and its mirror image pass apart and
  make a rule) failed. My first check of S1 had the phases on the wrong side.
- Not proven in Lean: the bound; that C is the body's move.
