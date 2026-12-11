# run2131 brief: the body machine, step 1 — integer slides on eight links (7 Dec, discussion)

Not started. Launch after runs 2129 and 2130 are back (their rule is the smooth reference).

## Idea (7 Dec)
The modem is a slide rule. On the Mercator scale φ = artanh u = ln tan(π/4 + θ/2) the factors of the
two-body rule are whole-number slides:

    N = e^{-2φ}            (clock: slide −2)
    D_∥ = e^{φ_V}          (exact Doppler factor along the motion; D⁴: slide +4 per unit rapidity)
    source N ≈ 1 − 2u      (slide −2)
    rapidities of motion add

A body is four χ, its four links forward and four back: the eight cube-corner directions, a spherical
3-design, which carries the moving field exactly through 1PN (side check of 7 Dec, notes/lab_notes.md).
Light is one χ on one link.

## Searched first
- BOD-002 (proven): speed of two amounts f, b on a line is tanh(½ ln(f/b)): the rapidity is half a log of counts.
- BOD-003 (proven): a cell's clock is e^{−2·rapidity}.
- BOD-069 (proven): one mark a bounce keeps momentum exactly IF the marks add in the rapidity.
- **BOD-070 / BOD-071 (settled, old map): in the model as it stood the FIELD u adds, not φ
  (proven from scattering; chosen by the walkers of 13 Nov by about 25σ, STA-049); u and φ cannot both add.**
  CAUTION (7 Dec): BOD-070/071 and STA-049 were settled on the lattice (scattering at cells, lattice
  walkers), which is no longer assumed; the objection may dissolve on a net. Treat it as a question to
  test, not a constraint. This is the fork the slide-rule reading must face: for ONE body either works; for TWO bodies
  "u adds" (superposed excess, the modem metric of runs 2122–2128) and "φ adds" (slide rule) differ at 1PN
  in the m1 m2/r³ term, i.e. exactly in the source factor of CRY-1796/1797.
- CRY-1556 (the modulation: thirty bits = steady part + periods 2, 3, 5), CRY-1797 (smooth 1PN two-body rule),
  CRY-1795 + the side check (eight links, exact D, 3-design).
- Nothing on file runs a body as integer counts in φ on eight links.

## What is tested
A. One body (mass m, at rest) and one test χ-pair (a light body). The field is held as INTEGER counts:
   per place, per link, the count n with φ = n/K (K a resolution, try K = 64, 256, 1024).
   The source writes its counts outward on its eight links; the test body reads its eight links with weights
   D⁴ (slide +4 per rapidity unit on each link, exact Doppler) and steps with clock slide −2.
   Measure: Newton's fall; perihelion 6πM/(a(1−e²)) per orbit; energy and angular momentum as counts.
B. The fork, two equal light bodies around a heavy one, then two comparable bodies, under
   (B-u) counts superpose in u = tanh φ, and (B-φ) counts add in φ.
   Measure: precession against EIH (batch.py 'eih' from sims/run2128) at q = 0.25, 1; total momentum
   count tick by tick.

## Predictions
1. A: Newton and the 1PN perihelion reached, errors falling as 1/K (pure resolution), no fitted number.
2. Energy and momentum: exactly constant as integer counts under the φ-adding rule (BOD-069);
   under u-adding, constant only to first order in u.
3. B: the fork shows at 1PN for comparable masses. Which wins is NOT predicted with confidence:
   the smooth result needs source factor 1 − 2u (CRY-1797); φ-adding gives the composition
   tanh(φ1 + φ2) = (u1 + u2)/(1 + u1 u2), a source-side factor 1 − u1 u2/(u1+u2)... — the analyst works
   out the effective c by hand BEFORE the run and states it; the run checks it. If φ-adding gives c = 2
   it supplies CRY-1797's source factor from the slide rule (would answer CRY-1799 for N); if not, the
   slide rule holds for motion and the clock but not for how sources combine (BOD-070 stands).

## How
- Small probe first (A at K = 64, one orbit), time it, extrapolate; dashboard.html + progress.json live.
- Lab notes: searched, tested, predicted (verbatim above), results, slips, limits; label textbook /
  our reading / new to us. One round; exactness to Lean later.
- Net, not lattice: positions are continuous; only the counts on the eight links are integers.

## Limits known in advance
Instantaneous reading (no retardation beyond the boost); 2PN not resolvable on eight links
(degree-4 anisotropy; the icosahedral twelve would be step 4).
