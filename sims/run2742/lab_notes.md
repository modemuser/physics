# Run 2742: the photon, the W3-B mix (why light is the Cartan direction the condensate does not see)

Test-driven physics: the targets are the chapter, src/python/physics/tests/machine/test_condensate.py (each with its
source), written first and seen red; then the physics in the package (physics/machine/condensate.py, structure only:
it names nothing). Record CRY-NEW-538.

## Searched first

The coordinator (brief), both registries, `photon Weinberg` and `electroweak mixing Higgs`: CRY-NEW-520 (the plate's
null movers +-u2 are the W pair, not the photon; T3 = u2/2 on the period-2 clock), CRY-NEW-532 (run 2736: the
dictionary's photon A = sin W3 + cos B as a Cartan direction, Z = W3 - sin^2 Q, sin^2 theta_W = Tr T3^2/Tr Q^2 = 3/8;
six Higgs doublets against one; the machine's light H_(u2) = W3 alone, an expected failure), CRY-438 (old put-in: the
tree-level unification angle and one-loop running), CRY-457 (Lean: an E8 Higgs quartic, two Higgs), CRY-344 (open:
sin^2 theta_W).

Mine, in the package (grep weinberg, theta_w, sin2 in physics/):
- physics/dictionary.py: weinberg_angle() = 3/8 (trace form), neutral(): W3, B, photon = W3 + B, Z = W3 - s2 Q as
  Cartan directions; higgs_roots(): the Lbar roots on the six pairs of ring places without k0.
- physics/light/__init__.py (run 2275): the photon's direction as six meetings, (1/6) sum of the day's five chronons
  + (1/2) u2; sin^2 = (1/2)/(1/2 + 5/6) = 3/8. The photon as a sum of meetings, not one.
- physics/modem/unification.py (run 2543): the one-loop b_i counted on E8's roots (gauge roots, three families' Weyl
  roots, one Higgs pair), the hinge's couplings at M_Z (1/30, 1/128, 1/10), where two couplings meet;
  hinge_weak_angle() = 15/64.
- physics/modem/projection.py, particles/pdg_views.py, particles/mass_law_guesses.py, neutrino_table.py: the hinge's
  sin^2 = alpha omega = 15/64 and m_W/m_Z = 7/8; pipeline.py and storeys.py: 3/8 from carrier norms.
- physics/machine/photon.py (runs 2728, 2731): the one rule; meet (a, -a) -> two lights carrying H_a; null_movers()
  = +-u2.
- physics/machine/trinification.py: sin^2 with g_L, g_R.
Read whole: tests/test_dictionary.py (the Cartan and Higgs parts), machine/photon.py, e8/bracket.py (the compact
basis, the invariant form), run 2736's and 2731's notes.

What is new relative to them: none of them has the condensate. CRY-NEW-532 names A and Z by their charges; run 2275
writes the photon as a sum of meetings. Neither says why A, and not H_(u2) or any other Cartan direction, is light.
Here: the direction a condensed root does not see, and the gauge bosons' masses from the bracket.

## Tested, and why (the targets, each a test)

1. The massless direction (Georgi and Glashow 1974; Weinberg 1967): in the tick's plane ker(w^2 - 1) = span(W3, B),
   the direction h with <h, v> = 0 for the condensed neutral Higgs root v is unique, couples as Q (PDG: e -1, u 2/3,
   d -1/3, nu 0, W +1) and makes the angle sin^2 = 3/8 with W3.
2. The masses from the condensate on the Standard Model's twelve generators (the roots lying in the period-2 and
   period-3 spaces, the Cartan of periods 1, 2, 3): one zero eigenvalue in the (W3, B) block, nine in all (eight
   gluons and the photon), m_W^2/m_Z^2 = cos^2 theta_W, tree-level rho = 1 (Veltman 1977). m_W/m_Z against PDG's
   masses (S043, S044).
3. Which of the Higgs doublets condenses: the PDG's one H (25).
4. e+ e- -> gamma, Z (PDG): the meeting [E_a, E_-a] = H_a's share along A couples by Q; the rest is the Z; nothing
   outside span(A, Z). The machine's light H_(u2): its shares on A and Z.
5. sin^2 theta_W(M_Z) = 0.23122 (PDG, the GUT review's MS-bar) from 3/8 by one-loop running with b = (41/10, -19/6,
   -7) (Georgi, Quinn and Weinberg 1974); the scale a target.
6. The photon's two polarisations, helicity +-1.
7. Q conserved at every vertex with the condensate and at every meeting; C (the conjugate condensate) gives the same
   masses and the same massless direction.

## Predictions (written before the tests were run)

1. GREEN. The trace form gives |W3|^2 = 1/2, |B|^2 = 5/6 (sum_a <h,a>^2 = 60 |h|^2). A neutral Higgs root has
   (T3, Y) = (-1/2, 1/2), so the unseen direction is W3 + B in charge units = Q, sin^2 = (1/2)/(1/2 + 5/6) = 3/8.
   The charged member (1/2, 1/2) would leave T3 - Y, the Weyl image under s_(u2): the doublet's members swap names.
   No root is parallel to A (|A|^2/|root|^2 = (4/3)/2 is not a square): light from one meeting is never pure A.
2. GREEN for the structure: spectrum in units g^2 |phi|^2 {0: 9, 1/2: 2, 4/5: 1}: m_W^2 = 1/2, m_Z^2 = 1/2 + 3/10 =
   4/5, ratio 5/8 = cos^2 theta_W, rho = 1 exactly. RED against PDG: cos theta_W = sqrt(5/8) = 0.7906 against
   m_W/m_Z = 0.8813 (the angle is unrun).
3. RED: twenty colourless neutral doublet roots (ten pairs of ring places, L and Lbar) give one and the same plane
   spectrum; nothing picks one doublet.
4. Photon share GREEN (couples by Q). "Nothing outside span(A, Z)" RED: an electron root also has a part on the
   ring's four Cartan directions (I expect about half of |a|^2 = 2). H_(u2): 3/8 on A, 5/8 on Z.
5. RED. With the scale where alpha_s and alpha_em (PDG) say the couplings meet: sin^2(M_Z) about 0.21 (the old
   failure of minimal SU(5) without supersymmetry). The scale from sin^2 alone is a fit (about 1e13 GeV).
6. RED: no structure for helicity yet.
7. GREEN.

## Results (computed, exact; tests/machine/test_condensate.py: red first 10 FAIL, 5 ok, 3 xfail (red.txt); now 13 ok, 6 expected failures (green.txt), about 6 s)

The package: physics/machine/condensate.py (names nothing): the tick's carrier spaces ker Phi_d(w) on the Cartan,
the directions a condensed root leaves unseen, the directions every vertex [E_v, E_a] keeps, the roots lying in a
carrier space, the compact generators, and the mass matrix from the bracket,
    M_AB = Re <[T_A, E_v], [T_B, E_v]>,   <X, Y> = sum_a conj(x_a) y_a + conj(x_H)^T C y_H   (= -Killing/(2 h^v)).
physics/modem/unification.py: weak_angle_from_three_meeting_at(1/alpha_em, 1/alpha_s), the existing formula with the
two couplings as arguments.

1. GREEN (prediction 1 held). ker(w - 1) is B's line, ker(w + 1) W3's (ranks of the four carriers 1, 1, 2, 4). For
   each of the six neutral Higgs roots, (T3, Y) = (-1/2, 1/2), the unseen direction in span(W3, B) is unique:
       h ∝ W3 + B (charge units) = Q,   <h, W3>^2/(|h|^2 |W3|^2) = (1/2)/(1/2 + 5/6) = 3/8,
   and scaled to W+ = +1 it gives u 2/3, d -1/3, e -1, nu 0 (pdg_mc). The charged member, (1/2, 1/2), leaves W3 - B
   = s_(u2)(A) up to sign: the same charges with each doublet's members named the other way. No root is parallel to
   A: |A|^2/|a|^2 = (4/3)/2 = 2/3 is not a square, so no one meeting [E_a, E_-a] = H_a is pure light.
   So, why A and not H_(u2): H_(u2) is seen by the condensate, <u2, v> = -1; A is the one direction of the plane it
   does not see. The selection is made by a root (v), not by a name.
2. GREEN (prediction 2 held). With one coupling in E8's form, g^2 = 1/|W3|^2 = 2, g'^2 = 1/|B|^2 = 6/5,
   g'^2/g^2 = 3/5 = tan^2 theta_W; on fields along W3 and B (kinetic Gram G = diag(1/2, 5/6)),
       M = (<W3,v>^2, <W3,v><B,v>; ., <B,v>^2) = (1/4, -1/4; -1/4, 1/4) -> canonically (g^2, -g g'; -g g', g'^2)/4,
   det 0 (the photon), trace (g^2 + g'^2)/4 = 4/5 = m_Z^2. From the bracket on the Standard Model's twelve
   generators (the 8 roots lying in the period-2 and period-3 spaces: six gluon roots and the W pair; the Cartan of
   periods 1, 2, 3): spectrum {0: 9, 1/2: 2, 4/5: 1}; m_W^2/m_Z^2 = (1/2)/(4/5) = 5/8 = cos^2 theta_W, rho = 1
   (Veltman 1977). RED against the PDG: sqrt(5/8) = 0.7906, m_W/m_Z = 80.3625/91.1879 = 0.8813 (the angle unrun).
   NEW, RED: with the ring's four Cartan directions light as well, the spectrum is {0: 13, 1/2: 2, 2: 1}: the
   massive neutral direction is v itself (|v|^2 = 2, of which 4/5 in the plane and 6/5 on the ring), m_W^2/m_Z^2 =
   1/4, rho = 2/5. rho = 1 needs the ring's directions heavy, or a condensate the ring does not see.
3. RED (prediction 3 held): 20 roots (no colour part, parts on both carriers 1 and 2, unseen direction A: the neutral
   members of the colourless doublets on the ten pairs of ring places, Higgs-shaped and lepton-shaped, and their
   opposites) give the same light and the same spectrum. Nothing picks the PDG's one doublet.
4. Amplitudes GREEN: H_a on the unit A is e Q(a) with e^2 = g^2 sin^2 = 3/4, on the unit Z (g/cos)(T3 - (3/8) Q) with
   (g/cos)^2 = 16/5, on every u, d, e, nu(e) root. "Nothing outside span(A, Z)" RED (prediction 4 held, the size
   was off: I said about 1; it is 6/5 for the left electron, 4/5 for the right): e_L: 2 - 3/4 - 1/20 = 6/5;
   e_R: 2 - 3/4 - 9/20 = 4/5, on the ring's four Cartan directions. The machine's light H_(u2) = 2 W3: shares 3/8 on
   A, 5/8 on Z, nothing else (W3 = sin A + cos Z).
5. RED (prediction 5 held). b = (41/10, -19/6, -7) counted on E8's roots (green). The scale where 3/8 holds,
   from the PDG's 1/alpha_em(M_Z) = 127.951 and alpha_s(M_Z) = 0.1180 with the three couplings meeting:
       t = (k/alpha_em - (1 + k)/alpha_s)/(b_1 + k b_2 - (1 + k) b_3) = 4.717,  M = M_Z e^(2 pi t) = 6.8e14 GeV,
       sin^2 theta_W(M_Z) = (1/alpha_s + (b_2 - b_3) t) alpha_em = 0.2076   (PDG 0.23122(4)).
   The scale from sin^2 alone (alpha_1 = alpha_2 only) is 1.0e13 GeV: a fit, and alpha_3 does not meet there. The
   package's hinge gives 15/64 = 0.2344 at M_Z, with alpha_1 = alpha_2 at t = 432/109 (6.0e12 GeV).
6. RED (prediction 6 held): no rotation about the move acts on the light's state; its helicity is not read.
7. GREEN (prediction 7 held). [E_v, E_a] = N E_(a+v) keeps Q on every root (the vacuum is neutral); the
   directions every vertex keeps are exactly the unseen ones; the found meeting keeps the charge on all 240 opposite
   pairs; E_-v (C) gives the same spectrum and the same light. No new rule of motion is added (the mass matrix moves
   nothing), so no new CPT test of motion is owed.

What this means for the bracket's whole meeting (run 2743): the light of a meeting is not H_a, and not H_(u2):
it is the part of H_a the condensate does not see, its projection on the massless directions (A, and the two neutral
gluons for quarks); the rest (Z, and with a single root also the ring's directions) is massive. That projection needs
a condensed root in the machine, which the meeting rules do not hold today; config.meeting_rules is not rewired here.

## Slips

- The test of the mass matrix first asked for the canonical entries themselves (irrational off the diagonal); before
  any green it was rewritten to the exact pair (M, G) and squares. The target is unchanged.
- test_rho_is_one_with_every_cartan_direction_light was written after the module (found on the way, while computing
  the numbers for the report), so its red was never seen before the code; it is an expected failure from the start.
- The first module spelled 1j (test_numbers, test_turn): now alphabet.i().
- Prediction 4's size was off (about 1 predicted; 6/5 and 4/5).

## Limits

- Which root condenses is put in by the test (the dictionary's neutral Higgs members, Q = 0): the textbook too
  defines Q as what the vacuum leaves unbroken; the structure shows that every candidate gives the PDG's charge set
  with sin^2 = 3/8, but not why the vacuum holds a doublet root at all.
- The gauge algebra the masses are read on (periods 2 and 3, Cartan 1, 2, 3) is found in the tick, but that the X
  roots and the ring are heavy is assumed: with the ring's Cartan light, rho = 2/5.
- The condensate is one root vector of unit size; no potential, no v = 246 GeV.
- Tests run: test_condensate, modem/test_unification, test_sides, test_config, test_numbers, test_turn,
  test_targets, test_procedure (the failures seen there are run 2741's atoms/spin_orbit, not this run's).
