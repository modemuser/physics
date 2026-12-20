# Run 2718: CPT on the plate; the half turn; one arrow (BOT-368)

Test-driven physics: the targets came first as tests (tests/machine/test_cpt.py), were run red, then the plate's
operations were written in the package (machine.plate: conjugate, invert, inverters, INVERTER, REVERSE_ROOT, reverse,
copy_plate; additive). No scripts here; the physics is in the package, the tests are the run.

## Searched first

The coordinator's search (brief, two sets of words, registry.py find and seen.py):

- `CPT mirror conjugation`: QUA-143 (computed: the fixed-order walk keeps three mirrors, chiral, inversion with
  conjugation and their product, and breaks inversion alone, conjugation alone and textbook CPT, "each because it
  reverses the order"), CRY-1107 (the sixty inverters of the turn; on the walk C and P act alike, CP = 1, CPT = T),
  BOT-241, BOT-246, BOT-254, BOT-368, QUA-138 (the walk undone at the opposite momentum is the walk with the thirds
  reversed), CRY-406.
- `time reversal antimatter`: QUA-142 (the chiral exchange runs the step backwards; not earned as antimatter),
  MAT-075, CRY-1107, WAL-169, WAL-177.
- Coordinator: CRY-641 (C = Rev K commutes with the inner walk: a symmetry, not a constraint), BOT-368 (the owner's hunch: one arrow for the hand and the matter sign).

Read in the package before writing: machine.plate (step, unstep, the four meeting rules, the Mirror), the tests
test_plate::test_mirror_is_an_involution_and_reversible and the fusion tests; tests/machine/test_world.py::
test_backward_is_the_antiparticle_forward_in_the_mirror_hand (E12's tick: a year run back is -w a_end forward with the
reflections in the reverse order and the links mirrored: the same statement for the world, with the reversed hand as a
second machine); pipeline.cpt_audit (C a -> -a, P w -> w^-1 by the reversed word, T delta -> -delta); HL-17
(Reversing the turn: the sixty inverters in four classes of fifteen, Lean TheInvertersOfTheTurn).

## Tested and why

The owner's hunch (16 Dec): going back in time is antimatter. Targets: Lueders 1954, Pauli 1955, Jost 1957 (CPT; the strong
reflection), Stueckelberg 1941 and Feynman 1949 (the antiparticle as the particle run backwards). On the plate:

    one tick:  (x, alpha, t) -> (x + g(alpha) e_(t mod 4), w alpha, t + 1),     g(alpha) = <w alpha, theta>
    target:    unstep^n = (CP)^-1 step^n (CP),   C: alpha -> -alpha (hidden too),  P: x -> -x (places and links)

Second brief (the coordinator, mid-run): the CPT half turn (Jost, Bargmann-Hall-Wightman) in the modem's projection
u = sin theta = tanh phi; the KMS period; and BOT-368 against the PDG's CPT, P and T numbers.

## Predictions (by hand, before the first computation; written here after it: slip 1)

1. C and P each negate every hop (g(-alpha) = -g(alpha); x -> -x), so CP commutes with the step: a symmetry, not a
   reversal; the brief's target fails on every plate. HELD.
2. A reversal Theta must invert the tick, c w c^-1 = w^-1 (an inverter, HL-17), reverse the links' order
   (j -> s - 1 - j) and keep the hop's size, which needs w c theta = +-theta. HELD; that only two of the sixty meet
   the last condition (+-c0, both at k = 0 of the coset written from c0) was NOT predicted.
3. As on the fixed-order walk (QUA-143): C alone and P alone are not symmetries, CP is. HELD.
4. Fusion breaks the reversal (two become one, never one into two going forward). HELD. The turning meeting keeps it:
   predicted, FAILED at first (the meeting sits after the hop going forward and before it going back), HELD once the
   meeting of the present tick is put on the boundary (Theta = Theta_0 M_t; M an involution). Passing the bit: not
   predicted; it breaks the reversal.
5. Labels: not predicted (computed).
6. Half turn: predicted the projection of theta + pi to be u -> -u with phi -> i pi - phi (HELD) and the reversal to
   keep the ticks pair (HELD by the reasoning that the reversal keeps which ticks carry a bit); that it flips the
   sides pair on all 240 roots was not predicted.
7. BOT-368: predicted from QUA-138 that on the Weyl step the reversed order is the step undone at -q (HELD) and that
   CP keeps the arrow (HELD, in the form that PT, sigma_y K at fixed q, keeps the step; the single Weyl step has no C).

## Results

All in tests/machine/test_cpt.py (13 ok, 5 expected failures, 1.2 s).

- The brief's target fails exactly: CP commutes with the step for every meeting rule (free, turning, passing,
  light, fuse, hydrogen): C x (x^mu -> -x^mu on the links) is an exact symmetry; the antiparticle with its
  displacement (T; x) inverted runs as the particle does, its lattice time T running backwards while the ticks run
  forwards. Expected failure: test_target_running_back_is_cp_running_forward.
- The plate's own reversal (test_the_plates_own_reversal):

      Theta: (x, alpha, t) -> (M x, c alpha, -t),  c = +-c0,  c0 w c0 = w^-1,  w c0 theta = -theta,
             (M x)_(3 - j) = (+-) x_j,   the meeting of the present tick first (True, 'light', 'pass')
      Theta(unstep^n S) = step^n Theta(S),   Theta^2 = 1

  holds for the free hop, the turning meeting and annihilation to light, both signs. c0 is an involution of W(E8),
  det +1, 4-dimensional +-1 eigenspaces; it negates 8 roots (one e, one e^c, u, u^c, two d, two d^c) and fixes 8
  (4 ring, 2 gluon, 2 W). Of the sixty inverters exactly +-c0 meet the hop (test_only_two_inverters_meet_the_hop).
- On the electron of ring place 0 and its opposite c0 is C itself: an electron and a positron run back ARE the
  positron and the electron run forward, with the links' order reversed (j -> 3 - j: space turned a half turn about
  one axis, lattice time kept) in place of parity (test_the_electron_runs_back_as_the_positron). The hunch holds
  here exactly.
- Labels (test_the_labels_of_the_two_reversals): -c0 keeps every name, Y and the hand and negates T3 on all 240
  (HL-17's class (+b, odd), the class of the walk's exact one-tick T in CRY-1147); c0 = C(-c0) conjugates every name,
  negates Y and the hand, keeps T3 (class (-b, odd)). No reversal negates every charge: on the 114 doublet roots c0
  leaves Q unnegated (an electron of L runs back as an antineutrino). Expected failure:
  test_target_running_back_is_the_antiparticle_on_every_root.
- Every meeting rule: fusion fails (not an involution: the reversed plate never wakes; 143 of 1500 chronons differ in
  the gas, the fused pair in hydrogen), passing the bit fails (it reads the bit just hopped <alpha, theta> and turns
  in theta; the reversal carries these to the bit about to hop and to w^-1 theta; 275 of 400 differ). Expected
  failure: test_target_every_meeting_runs_back.
- Half turn (Jost): -1 on four dimensions is det +1, the half turn in (tau, x) and (y, z), not orthochronous; the
  boost at rapidity i pi is -1 on (t, x) (fact). The projection at theta + pi reads -u, with phi' = i pi - phi; the
  half turn is its own conjugate under i -> -i (fact). The reversal's reading is the half turn's on the sides pair
  (u_s -> -u_s on all 240, since g_t(c a) = -eps g_(1-t)(a) swaps odd and even ticks; C keeps u_s), not on the ticks
  pair (u kept on all 240). Expected failure: test_target_cpt_is_the_projection_of_the_half_turn.
- KMS: not tested. The package has no imaginary-time period (grep KMS, Matsubara, thermal period: none); the place it
  would sit is the thread's U(z) = exp(-z H) (config law_the_thread, theta = 0 the count, pi/2 Schroedinger, pi the
  carried sign).
- BOT-368 against the PDG (physics.data.pdg; no new data module: the PDG's summary tables carry what the brief
  named through other experiments, said here): CPT, equal masses: a lone -a runs a lone a's path inverted at every
  tick on all 240, relative difference 0, below |m(K0) - m(K0bar)|/m < 6e-19 and (m(e+) - m(e-))/m < 8e-9 and within
  the pbar/p charge-to-mass error (target reached in that reading: the plate has no mass of its own). P maximal: the
  labels put weak isospin on L and Q (left) on every root and on e, u, d (right) on none: xi = 1, inside the PDG's
  xi P_mu = 1.0009 +0.0016 -0.0007 (reached, in the labels). T as much as CP: the PDG's A_T = 0.0066 +- 0.0016 against
  4 Re(eps) = 0.00638 holds; the plate keeps CP on every rule and breaks the reversal on fusion and passing: FAILED
  (expected failure test_target_t_is_broken_as_much_as_cp). The Weyl step: W_rev(q) = W(-q)^-1, cos E_rev(q) =
  cos E(-q) = ccc + sss; P alone and T alone each carry the step to the reversed order run back; PT keeps it. So the
  arrow is the hand (P) and equally T; it is not C times P; the single Weyl step has no C of its own.

QUA-143's bearing: the plate repeats its pattern for C and P (each alone breaks, CP holds), and like CRY-1107 C and
P act alike on the hop. It differs on CPT: on the walk textbook CPT fails because each of C, P, T reverses the fixed
order; on the plate a reversal exists (the order of links and the tick are reversed by Theta itself, c0 being an
inverter), so CPT = CP Theta holds for the free hop, turning and light, and fails only through two meeting rules.

## Slips

1. The predictions were derived by hand before computing but written into these notes after the exploratory
   computation (scratch scripts, not kept).
2. The first check of the turning meeting compared Theta without the boundary meeting and failed; the boundary
   meeting was added after seeing it (a convention of where the meeting sits in the tick, not a fit).
3. For 'fuse' the boundary meeting would make the hydrogen and the one-fusion plates pass trivially (it fuses the
   start), but it is not an involution, so Theta with it is no bijection; reverse() gives 'fuse' none.

## Limits

The labels are the package's (reading A, the tick's frame). The plate's P is on the four links; a parity of space
alone (J/2 - I on the links) is not a map of the plate. "Mass" in the CPT target is whatever the screen reads from a
lone chronon's run. The walk part uses the single Weyl step only (no pair walk of QUA-143 in the package). No Lean.
test_paper now fails (a new module with five expected failures: the letter's count and the article's appendix B).
