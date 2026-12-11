# Run 1035: the rule that carries two fields; the eight links as two fours (2026-11-18)

Follow the kinds of things. (Earlier: copies may be two paths to the same destination.) Probing.

Run 1030 found one turning rule on the eight links that carries two things of the field's kind: (+, -, -, +),
the present rule with the pattern "by all three directions" passing as well as the pattern "all equal".
Question: is the second thing a copy of the field, and how do the two relate?

What I found in a scratch calculation before writing this (so these are checks, not predictions):
1. The pattern "by all three directions", chi(e) = e_x e_y e_z, is +1 on four of the eight steps and -1 on the
   other four. Each four are the corners of a tetrahedron: (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1) and their
   negatives. So the eight links of a site are two fours.
2. The rule (+, -, -, +) is: each four is turned around by itself, "twice the mean of your own four minus
   yourself". The field's rule does the same with all eight together.
3. Multiplying every link amplitude by chi, and by -1 at every step (the twist), turns a solution of the
   two-field rule into another solution of the same rule: the second field is the twist of the first.
   The twist turns the field's rule (+, -, -, -) into the rule (+, +, +, -), the other rule of run 1030 that
   carries one field.
4. The exact law of the two-field rule: the four travelling phases are +-nu and pi +- nu with
   cos^2 nu = (ccc)^2 + (sss)^2, ccc = cos px cos py cos pz, sss = sin px sin py sin pz.
   That is the mean of the squares of the half traces of paper II's massless body, ccc + sss, and of its
   mirror image, ccc - sss; and cos nu is the size of the mean of e^{i p.e} over the four links of one tetrahedron.
   The field has cos nu = ccc; the body ccc + sss; the mirror image ccc - sss. All four agree where sss = 0,
   that is along the axes and on the faces.

`fours1035.py` checks 1 to 4 at random momenta.

## Results (`res_fours.json`). All four checks are exact.

- The rule (+, -, -, +) equals "twice the mean of your own four minus yourself" (difference 0).
  The two fours: (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1) and (1,1,-1), (1,-1,1), (-1,1,1), (-1,-1,-1).
- The twist (every link amplitude times chi) turns the two-field rule's step into minus itself, and the field's
  step into the step of the rule (+, +, +, -): both to 0.
- The four travelling phases of the two-field rule are +-nu and pi +- nu with cos^2 nu = (ccc)^2 + (sss)^2:
  1e-15 at 200 random momenta; cos nu is the size of the mean of e^{i p.e} over one four (3e-16).
- At |p| = 0.5 along a body diagonal: field 0.4930, two-field rule 0.4923, body 0.4418, its mirror image 0.5397.

Summary of run 1035.
- The eight links of a site are two fours, the two tetrahedra of the cube. The pattern "by all three
  directions" says which four a link belongs to. It is also where the handed part of paper II's body sits
  (run 1034).
- Three things from one pair of fours:
    the field         the two fours are turned around together          cos nu = ccc
    the two-field rule each four is turned around by itself             cos^2 nu = (ccc)^2 + (sss)^2
    the body           the two fours enter with the weights 1 + i chi    cos E = ccc + sss  (mirror: 1 - i chi, ccc - sss)
  They agree wherever sss = 0, along the axes and on the faces.
- The second field of the two-field rule is the first one twisted: a copy, exactly, not a new thing.
  The other one-field rule of run 1030, (+, +, +, -), is the field's rule twisted.
- So of the eight rules of run 1030, the four whose things travel alike in all directions are: the field, its
  twist, the two fours kept apart, and nothing at all.
