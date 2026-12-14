# Run 2442: the full tick on E12 = E8 + L4, in the package

Searched first: CRY-1057 (Lean: T_j n_k = n_k + n_j + theta), CRY-NEW-235 (the correction to the block matrix),
CRY-781 and CRY-556 (the turn above E9 is a boost with a Salem stretch), CRY-1413 and CRY-1503 (the T_j are not the
machine's step; mixed sides).

Tested: the full T_j as code (`physics.modem.e12_tick`, tests in `tests/modem/test_e12_tick.py`), not as a probe
script: on a root at the origin it is the machine's tick; it sends the other links to n_k + n_j + theta; it keeps E12's
form; each corner alone does not; in the order t mod 4 and in the balanced order it stretches; a lone root leaves the
roots.

Predictions: none written before; the work went straight into the package. Asked beforehand (CRY-NEW-235): does
a shift of every place matter, does a lone body move along time only, do two ways to one point carry different bits.

Results (exact characteristic polynomials; the stretch in digits):
- One corner alone (theta without the shear, or the shear without theta) is not an isometry of E12's form. The 0 and
  the 1 go together; so do theta and the shear.
- t mod 4: four ticks have charpoly (x^2 + x + 1)(degree 10); stretch 1.261230961 a tick = E12's Coxeter element's.
- Forward then mirror: eight ticks have (x - 1)^4 (x^2 + x + 1)(x^6 - 6x^5 - x^4 - 4x^3 - x^2 - 6x + 1); stretch
  1.2579138 a tick, along a null direction whose E8 part is near the highest root.
- A lone root at the origin, balanced order: after 4 ticks the place is (1, 1, 1, 1) and the E8 part has norm 14 (not a
  root); after 30 ticks the place is (288, 220, 139, 182).
- Shift: T_j is linear, so a shift d of every place adds T_j(0, d) = (s_d theta, d + s_d e_j): the root changes with the
  absolute place. Only one chronon's difference from another evolves by T_j alone.

Reading: the 0 and the 1 of the machine's tick are exactly what switches off E12's stretch. Restored, the tick is E12's
turn: a boost along a null direction (CRY-781), growth, not interference. Two ways to one point were not compared: no
root survives a year.

Limits: the stretch's direction checked in digits; nothing in Lean beyond CRY-1057. Not wired into places or the world:
with it every place grows by about 1.26 a tick.
