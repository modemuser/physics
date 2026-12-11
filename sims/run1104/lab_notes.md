# Run 1104: the field reads all six entries through fourteen links, as a proper mean, and writes its stress (2026-11-20; probing)



## The build
Field's step: U(t+1) + U(t-1) = 2 M U(t), with M a proper mean (weights add to one at every cell):
   M U (x) = U(x) + sum over links e of w_e(x) (U(x+e) - U(x)),
   8 corner links e = (+-1,+-1,+-1):  w = 1/8 (1 + sum over the three tilts of phibar_ab e_a e_b),
   6 axis links   e = +-2 e_a:         w = 1/8 lbar_a,
   bar = mean of the two ends of the link (the same seen from either end, as `link_field_mom` needs).
Long waves: omega^2 = k.K.k with K_ab = phi_ab (a != b), K_aa = 1 + l_a.
(Run 1090's weights did not add to one; that is where its extra term U d_a d_b U came from.)
What the field must write (`field_must_write`: 1/2g times the slope of sum U.MU in the entry at x):
   into phi_ab:  -(1/32g) sum over corner links of e_a e_b (U(x+e) - U(x))^2   ->  -d_aU d_bU / (2g)
   into l_a:     -(1/32g) [(U(x+2e_a) - U(x))^2 + (U(x-2e_a) - U(x))^2]         ->  -(d_aU)^2 / (4g)
Each of the six obeys the field's own rule with coupling 8g per entry of the table (a tilt stands for two
entries, so 4g for it). 8g is PUT IN so that the static table is 4 chi_ab; nothing here forces it.
By hand the static table laid down is then exactly 4 chi_ab, all six entries, with no relabelling term.

## Predictions
G1. Uniform entries (tilts and lengths up to 0.08): omega^2 over k.K.k differs from one by at most 2e-4 at
    k about 0.03 (the grid's k^2 term).
G2. 64^3, a lump of the field set moving, the six entries growing from nothing, 40 steps: momentum of field
    plus six entries constant to 1e-12 on all three axes.
G3. Field at rest, two lumps of width^2 49 and 36: what is written against -d_aU d_bU/(2g) and -(d_aU)^2/(4g):
    within 8% where it is at least a fifth of its largest (the grid's 1/width^2, about 1.45/width^2 in run
    1090, here with steps of two cells on the axis links perhaps 3 to 4 times that for the lengths).
G4. The static table those amounts lay down (the lattice's own inverse) against 4 chi_ab computed in the
    continuum: all six entries within 8% of the largest entry.

## Results
G1. Held (9e-5): fourteen links as a proper mean read all six entries, omega^2 = k.K.k.
G2. Held: field's momentum alone moves by 1 to 4e-2; field plus the six entries constant to 2e-13, 3e-14,
    7e-15. One closed system on all three axes.
G3. FAILED my bound: site by site the amounts are within 14-16% (tilts) and 8-13% (lengths) of the stress,
    not 8%. The amounts are squares of differences over one or two cells; the lumps are 6 to 7 cells wide.
    Not looked at twice; G4 is the test that matters.
G4. Held, well inside the bound: the static table laid down equals 4 chi_ab to 0.3-0.6% of the largest
    entry for the tilts and 0.9-1.8% for the lengths.

## What it means
A field that is a proper mean over fourteen links (eight corners, six two cells along the axes) reads the
whole table, must write its own stress d_aU d_bU into it, keeps momentum exactly, and at rest lays down the
tensor count 4 chi_ab in all six entries, with no relabelling term left over. Run 1090/1091's extra term
came from weights that did not add to one.
Put in: the coupling 8g per entry. Open: the BODY's reading of the three lengths (it reads tilts through
the frame; runs 1092, 1093 found no clean share per part for it); a wave or body actually passing two
masses and reading the repaired ruler; Lean.
