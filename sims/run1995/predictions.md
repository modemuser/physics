# Run 1995: predictions (closed before any computation of this run)

7 Dec 2026. Question: the smallest change to class C's construction (CRY-1742, CRY-1704) that lets the mass operator
see v(a) and v(b) separately, with nothing put in beyond the frames on file; what it then gives, for every value of
the amounts; then the test against the measured masses on file (a guide).

Searched first: `registry.py find` 'leg weight mass table' (0 records), 'lepton down split own time' (0 records);
`seen.py` 'weighted bracket leg frame' (0 lines), 'class C single leg' (0 lines). Read: CRY-1736, 1739, 1742, 1750,
1751, 1755, 1756; lab notes of runs 1987, 1992, 1993; run 1968's and 1979's code. Not on file: any table whose entry
reads a single leg.

By hand before running (from run 1968's printed class-C tables): if an entry (a, b) is multiplied by a number that
depends on the legs, the zero pattern stays, and the down-type table sees FIVE numbers x1..x5 per kind:
D = [[0, b x1, v x2/sqrt2, 0], [0, 0, 0, a x3], [b x4, 0, a x5, 0]], so with y = a^2, z = b^2, u = v^2/2:
m1^2 = y x3^2;  m2^2 + m3^2 = z (x1^2 + x4^2) + u x2^2 + y x5^2;  m2^2 m3^2 = z (z x1^2 x4^2 + y x1^2 x5^2 + u x2^2 x4^2).

P1. As it stands every entry of class C reads only the joining root (its amount, the sign of the bracket); no entry
    reads a single leg. Expect: confirmed.
P2. The five-number form above holds for every multiplicative variant (after the mirrors' projection), if the weight
    does not change the kept sectors. I am not sure the weights are equal on mirror partners for 1~4 (equal own time,
    different spatial parts, CRY-1742): for T-weights yes, for <v_a, v_b> perhaps not.
P3. Older labels: own time has no generation term, so every weight that is a function of one leg's own time (T, m^2 =
    (3/4)T^2 - 5, the drift if it is a function of T and m^2) is one number per kind: lepton table = c x down table,
    the ratios within a kind stay equal, and the test fails exactly as CRY-1751's did (10.5 and 0.37). Expect
    T(e) = 18, T(d) = 10, 2, -6 by colour, T(e^c) = -14, T(d^c) = -6, 2, 10. Only <v_a, v_b> = (m_a^2 + m_b^2 -
    m_h^2)/2 has a generation-pair term (m_h^2 = 4 or 8), the same additive term for lepton and down on different
    constants: 188, 186 against 44, 42 (or -4, -6 for the colour with T = 2): lepton = down breaks there, weakly.
P4. Tick's labels: single-leg quantities depend on the place (g = (2,-4,-4,2,4)), so lepton = down breaks for every
    variant, not by a common factor. Direction: I do not know. Guess: no variant reproduces the measured lepton masses
    from the down masses within the tolerances (1.3 within a kind, 2 across).
P5. Colour: every single-leg weight differs between the three colours of a quark (older: 8 apart; tick: g_k, g_k-2,
    g_k-2), so a per-colour weight gives a quark a mass that depends on its colour; a colourless reading needs the
    colour sum of the leg (the -12w / -16 in own time of CRY-1755). Expect: the colour sum enters every variant.
P6. The counts (E, Q) of a root equal those of its opposite and (guess) are one class per kind, so the modem's angle
    of a leg is a number per kind in both labellings: lepton = c x down, fails like P3. Not sure for the tick's labels.
P7. Some weights vanish on a leg (T = 0 or a null frame): then a mass is 0 for all amounts. Guess: this happens for at
    least one variant.
P8. Up type: with weights the up table keeps one factored mass (b x)^2 and a 2 x 2 block; alone (free amounts) no
    relation; tied to the down type, I expect failure as in CRY-1751.
Tolerances as run 1987: 1.3 within a kind, 2 across kinds (quark against lepton; scales as the files hold them).
