# Run 1038: the two angles as masses: rest, inertia, handedness (2026-11-18, probe)

The second mass, is it of the same size, is it a rest mass or not? Probe.
Two angles: D on what bounces (mass D/2), beta between the two fours. Law (proven, run 1037):
cos E = cos(D/2) (cos(beta) ccc + sin(beta) sss). Write it cos E = cos(m) ccc + h sss with
cos m = cos(D/2) cos(beta) and h = cos(D/2) sin(beta). Paper II's body has cos E = cos(mu) (ccc + sss): m = mu,
h = cos(mu). All numbers below are from the rule's step on the eight links at given momenta (eigenvalues), with
packets taken as weights over momenta; no run on a grid.

Predictions.
R1. Rest: for the bounce alone (D/2 = m), the twist alone (beta = m) and the body (mu = m), the phase at rest is
    m, to 1e-13. So both angles are rest masses of the same size, angle for angle.
R2. Inertia: for small momenta E = m + p^2 / (2 tan m) for all three, in every direction: the second
    difference of E at rest is 1/tan(m) to 1e-5. Same inertia, tan(m), for the same rest phase.
R3. They differ only in the handed part h: 0 (bounce), sin m (twist), cos m (body). With both angles h goes
    from -sin m to sin m; the body's cos m is inside that only for m >= pi/4 (the bound of run 1037).
    A packet (width 6 sites, weights over its momenta) with mean momentum 0.5 along a body diagonal and the
    other sense: for h = 0 the two speeds are equal and opposite; for h not 0 both are shifted by the same
    amount along (1,1,1), about -h p^2 / (3 sin m) per axis before averaging.
R4. The largest angles: at D = pi nothing moves (run 1036). At beta = pi/2, D = 0 the law is cos E = sss: at
    rest E = pi/2 and the inertia is infinite, but it is not frozen: guess, the packet of R3 moves at about
    p^2/3 = 0.08 per axis, the same way for both senses of the momentum.
R5. Against the adopted step (proven: sin E = cos(theta) sin E0, cos E0 = cos(mu) (ccc + sss)). At rest it is the
    two-angle law with D/2 = theta, beta = pi/2 - mu and the phase counted from a quarter turn (E -> pi/2 - E),
    exactly. Guess: in motion they differ, at |p| = 0.5 by more than 0.01.

Results (`masses1038.py`, `res_masses.json`).
R1 held: phase at rest = m to 3e-16 for the bounce alone and the twist alone, m = 0.1, 0.5, 1.0.
R2 held: inertia = tan m to 2.5e-5 along axis, face and body diagonal, for bounce, twist and body.
R3 held in kind, not in size. Packets 6 sites wide, mean momentum 0.5 along (1,1,1) and the other sense, speed
   per axis:   m = 0.5: bounce +0.352 / -0.352; twist +0.302 / -0.401; body +0.258 / -0.441; mirror the reverse
               m = 1.0: bounce +0.158 / -0.158; twist +0.086 / -0.229; body +0.112 / -0.204
   The shift is along -(1,1,1) for h > 0, the same for both senses. Its size is 0.6 to 0.85 of my lowest-order
   estimate (-0.050 against -0.083 for the twist at m = 0.5): at |p| = 0.5 the next orders count.
R4 held: beta = pi/2: at rest E = pi/2; the packet moves at -0.0769 per axis for both senses of the momentum
   (guess 0.08 in size; the sign is along -(1,1,1)). At D = pi: 0.
R5: at rest exact (1e-16). In motion they are not the same at all: at |p| = 0.5 the adopted step has 0.564
   where the two angles give 0.257 (theta 0.2, mu 0.3); with the phase counted from a quarter turn the two-angle
   thing loses phase with momentum where the body gains it. So the likeness of cos Omega = cos theta cos mu and
   cos m = cos(D/2) cos beta is one of form at rest only. My hunch at the end of run 1037 was wrong.

Summary. Both angles are rest masses, of the same size angle for angle, with the same inertia tan m; a thing
with both has cos m = cos(D/2) cos(beta). They differ in one number, the handed part h = cos(D/2) sin(beta):
the bounce gives none, the twist gives sin m, the body of paper II has cos m. h shifts the speed of a packet
the same way whatever the sense of its momentum, along a body diagonal. The heaviest twist (pi/2) has infinite
inertia and still drifts along the diagonal; the heaviest bounce (pi) is frozen. The two angles are not the
two flips of the adopted step. All from the law at given momenta; nothing was run on a grid.

Added after the hostile read. "Law (proven, run 1037)" at the top is too strong: proven are `pass_part`,
`twist_law` and `mass_law`; that the hop has the mean of `twist_law` on the twisted pattern, and that the phases
are those of P A P on what passes, are by hand (checked again by the referee by algebra).
