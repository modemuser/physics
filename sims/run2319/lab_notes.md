# Run 2319: more physics into code: laws as asserts
Tom (12 Dec): "let's put more of the world into physics as we understand it, into code ... confinement itself hasn't
been tested yet. This is an easy test to add, isn't it? What other easy tests should we add? Pauli's exclusion
principle comes to mind." And: "confinement or Pauli exclusion principle isn't really the function, the code itself is
more like an assert, isn't it?"
So: a law that says what cannot happen is an invariant (an assert guarding the functions that build states); a reading
that says how much is a function. New: physics.particles.invariants (the asserts), physics.particles.hadrons (the
builders they guard).
## Searched
registry/seen: "Pauli exclusion" (QUA-102, MAT-007 open; CRY-162 Cl(10) mode exclusion, old crystal), "confinement"
(MAT-111 open: confinement as bookkeeping; MAT-140 colour singlet of three strands), "charge quantization" (CRY-028
put-in), "colour singlet", "anomaly cancellation" (MAT-155, CRY-109 proven in Lean, old labels). Established results
hollow and cheap: H-112 (pi0 -> 2 gamma; run 2177 had the count 1 in the tick's labels), H-115 (eightfold way),
H-116 (Delta, four charges; run 2180 had charges in the tick's labels). New here: all of it in the one label set, as
asserts and package functions with tests.
## Predictions
A1 (Pauli, by structure): every root with a hand has occupations in {0, 1} on five modes (force, plus (1,1,1,1,1) where
   it has a -1); the left hand is the even subsets (0, 2, 4 occupied: 1 + 10 + 5 = 16 kinds), the right the odd. The
   hand is (-1)^N. Two left roots that share an occupied mode never add to a root (no double occupation by meeting).
A2 (confinement as an assert): the colourless combinations of quark roots are q q q one per colour and q qbar of one
   colour; every colourless combination of family roots has integer charge; a single quark never is colourless.
A3 (hydrogen): Q(uud) + Q(e) = 0 exactly; Q(udd) = 0; one family's charges, Y and Y^3 add to zero (anomaly).
A4 (H-116): uuu, uud, udd, ddd have Q = 2, 1, 0, -1; Pauli with colour: three identical quarks fit because the colour
   singlet of three is antisymmetric and there are exactly 3 colours.
A5 (H-115): with u, d and the down-type of a second family (s), the symmetric flavour threes are 10 with charges and
   strangeness of the decuplet (Omega- = sss, Q = -1); the octet's charges follow.
A6 (H-112): the pi0 -> 2 gamma count N_c sum (2 T3 Q^2) over u_L, d_L = 3 (4/9 - 1/9) = 1 (the count only; no rate).
## Results (physics.particles.invariants, physics.particles.hadrons; tests/test_particles.py: test_pauli_by_structure,
## test_confinement_asserts_and_integer_charges, test_hydrogen_is_neutral_and_a_family_cancels; tests/test_established.py:
## test_H_112_pi0_two_photon_count, test_H_115_eightfold_way_charges_and_strangeness, test_H_116_delta_four_charge_states)
- A1 HELD, with one correction: all 200 roots with a hand occupy five modes at most once; left = 2 modes (Q, u^c,
  e^c: 50 roots) or 4 (d^c, L: 50), right = 1 or 3; hand = (-1)^N exactly. The empty set (the sixteenth kind) is not a
  root with a hand: it is a ring root (run 2180's mover), so "1 + 10 + 5" is 10 + 5 with a hand plus one ring root.
  SLIP: my first form of the second clause ("two roots that share an occupied mode never add to a root") is ill-posed:
  occupations are representatives modulo (1,1,1,1,1), and Q + d^c -> Lbar (SU(5)'s 10 x 5bar -> 5) overlaps without a
  double occupation (1800 such pairs). The well-posed form holds: of 1300 pairs in the same mode state, none adds to a
  root.
- A2 HELD: a lone quark or antiquark always trips check_confined; every colourless set of up to three quark roots and
  conjugates (one family) has an integer charge; three quarks are colourless only one per colour.
- A3 HELD: Q(uud) + Q(e) = 0, Q(udd) = 0 exactly; over the fifteen kinds of a family sum Q = sum Y = sum Y^3 = 0.
- A4 HELD: Delta charges 2, 1, 0, -1; three identical quarks fit with exactly three colour slots.
- A5 HELD: decuplet (charge, strangeness) exactly the textbook's, Omega- = sss at Q = -1, for s at any other ring
  place; the octet's charges p, n, Sigma+, Sigma0, Lambda, Sigma-, Xi0, Xi-.
- A6 HELD: the pi0 count is 1 at every ring place.
## Not done
- registry/established.json: H-112, H-115, H-116 stay 'hollow' until records are written for these tests (a state
  'part' needs records); one registry pass for runs 2310 to 2319 is owed (m_d = m_e, the doublet, the seesaw too).
- check_confined guards the builders only; the screen does not yet call it (nothing there builds bodies from roots).
