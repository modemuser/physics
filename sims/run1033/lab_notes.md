# Run 1033: does an angle in the turning rule give a thing with mass? (2026-11-18)

Probe mass. (Also: copies of the flow may be two paths to one destination; take all flows into account.
Radiation is to be closed before the papers are done, but not now.) Probing; nothing adopted.

## By hand, before the run

On the eight links the rule gives each of the four patterns a number. Runs 1030 to 1032 used +1 and -1. A thing
travels when the rule treats it and its partner alike. The field is the pattern "all equal" with the pattern
"by direction" as its partner.
Now let the rule treat the partner almost alike: turn the pattern "by direction" by a small angle more than
the field's rule does. (On eight links that needs amplitudes with a phase, as the body of paper II has. With
real amplitudes an angle is a turn between two kinds of one sort, which exist on the 27 links.) Write D for
the angle.
At long wavelength only the two patterns matter. Going one link by q turns one into the other; the rule gives
them the phases 0 and D. Two levels, a distance D apart, coupled by q: the phase per step is

    D/2 +- E,    cos E = cos(D/2) cos|q|     (two-pattern estimate),

which for small values is E^2 = (D/2)^2 + q^2: a thing with the mass D/2 that moves at the field's speed when
it is fast and stands when it is slow. This is the form of paper II's body, cos E = cos m cos p.

Predictions, written before the run.
M1. Long wavelength (|q| up to 0.1), D = 0.2 and 0.6: E^2 = (D/2)^2 + q^2 to 1%, the same in all directions.
M2. A guess: at all momenta, exactly cos E = cos(D/2) cos q_x cos q_y cos q_z, the field's own law with the
    factor cos(D/2). Along an axis that is paper II's cos E = cos m cos p with m = D/2.
M3. D = pi: E = pi/2 at every momentum: the thing cannot move. That is the heaviest body of paper II.
M4. The other six modes still do not travel.

## The run. `mass1033.py`

  law     the eight phases per step at random momenta, for several angles; against M1 to M4
  which   the same with the angle put on the pattern "all equal" instead, and on both odd patterns

## Results (`res_law.json`, `res_which.json`)

(My first version paired the modes wrongly and printed nonsense for the larger angles; the second follows the
mode most like "all equal" and the one most like "by direction along q".)

law. E is half the distance in phase between the two modes of the pair; "law" is arccos(cos(D/2) cos qx cos qy cos qz).
  angle D   mass D/2   long waves: error of E^2 = m^2 + q^2    along an axis, |q| = 0.2, 0.5, 1.0     face diagonal, same |q|: E against the law
  0         0          0.1%                                     exact                                  exact (the field)
  0.2       0.1        0.5%                                     exact: 0.2233, 0.5091, 1.0032          0.2226 / 0.2230, 0.5026 / 0.5039, 0.9554 / 0.9581
  0.6       0.3        0.9%                                     exact: 0.3589, 0.5765, 1.0284          0.3561 / 0.3587, 0.5616 / 0.5720, 0.9624 / 0.9858
  1.5       0.75       1.0%                                     exact: 0.7712, 0.8735, 1.1644          0.7620 / 0.7711, 0.8216 / 0.8711, 0.9994 / 1.1342
  3.0       1.5        4.4%                                     exact: 1.5014, 1.5087, 1.5326          1.4307 / 1.5014, 1.2929 / 1.5085, 1.0863 / 1.5299
  pi        pi/2       7.4%                                     exact: 1.5708 at every |q|             1.4710, 1.3235, 1.0935 against 1.5708
  Along an axis the pair sits exactly about the phase D/2; off the axes the centre moves as well.
- M1 held for angles up to 1.5 (to 1%), not for 3.0 and pi.
- M2, my guess, holds exactly along a lattice axis and nowhere else. Along an axis it is paper II's law
  cos E = cos m cos p to all digits, at every mass.
- M3 holds along an axis (E = pi/2 at every momentum: it cannot move), not off the axes.
- M4: I did not test it properly. At small momentum the other six stay within 0.001 of where they were.

which. Where the angle is put does not matter for the pair, only the difference between the thing and its
partner. With the angle 0.6 at |q| = 0.054 the pair is at 0.3 +- 0.3048 (or mirrored) in all four placements;
the two-level estimate gives 0.3 +- 0.3048.

Summary of run 1033.
- A turning rule that treats the field's partner by an angle D differently from the field makes the field's
  pair into a thing with mass D/2: E^2 = m^2 + q^2 at long wavelength, the same in all directions, to 1% for
  masses up to 0.75. Fast, it moves at the field's speed; slow, it stands.
- Along a lattice axis this is exactly the law of paper II's body, cos E = cos m cos p, at every mass, and at
  the angle pi the thing cannot move along an axis at all: the heaviest body.
- Off the axes heavy things are not alike in all directions (2% at mass 0.3 and |q| = 0.5; 6% at 0.75).
- So the field and the body are the same walk on the same eight links with one number changed: how the
  rule treats the pattern by direction. Angle zero: the field. A small angle: a light body. The angle pi: the
  heaviest body. (On eight links an angle needs amplitudes with a phase.)
- Not done: the same with real amplitudes on the 27 links (an angle as a turn between two kinds of one sort);
  what the other six modes do at large angles; how this body relates to the four-amplitude body of
  `Dirac3.lean`, which has spin and is alike in all directions at long wavelength for every mass.
