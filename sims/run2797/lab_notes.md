# Run 2797: the neutral partner of the pi+, asked of the machine

18 Dec. Branch `physics/pi0-from-the-machine`. Module `physics.observer.particles.neutral_partner`, tests
`physics/tests/observer/particles/test_neutral_partner.py`.

## Searched first

`scripts/registry.py find` with: pi0; isospin triplet; neutral pion mixture; u ubar d dbar; omega meson singlet;
cocycle sign convention; pion; isospin; meson; Frenkel-Kac; nonet. Grep of the package for pi0, isospin, eps, jacobi.

What exists:
- CRY-NEW-532 (the dictionary in layers): hadrons from quark entries; pi0 = (u, ubar), omega = (u, ubar), code 111;
  the expected failure `test_target_every_named_hadrons_quark_content_is_the_schemes` (test_one_dictionary).
- CRY-NEW-387 (composites on the sides, run 2575): five compositions; pi0, omega, phi sum to the zero vector under the
  whole rule; `test_spin_and_strangeness_are_not_on_the_sides` asserts omega's mass = pi0's under every composition.
- CRY-NEW-524 (run 2727, `physics.math.e8.bracket`): E8's algebra with the cocycle, Jacobi, the 2^28 representatives a
  gauge, the two-body meeting Omega (split Casimir) on the weight-nought pairs with spectrum -1, -1/2, -1/5, 1/30, 0,
  the tick lifted to the algebra (order 30).
- CRY-1938, CRY-1953 (runs 2180, old labels): quark-antiquark SUMS; "pi0 = 3 h_c" as a Cartan direction; corrected:
  no meson identification is made. Those are sums of roots, never a combination of two pairs.
- CRY-NEW-49, CRY-NEW-291, test H_112: pi0_count = N_c sum 2 T3 Q^2 = 1 (green).
- observer.particles.mixing aligns a doublet's lower member by eps(W, a_upper) (the same sign used here, on one root).

New relative to these: the step of a root acting on a PAIR of root vectors (E_a (x) E_b in g (x) g), the neutral member
of the pi+'s multiplet as a combination of two pairs, its independence of the cocycle's representative, the singlet,
and what the meeting Omega and the tick do to the two combinations. No earlier record has a combination of pairs.

## Tested

1. T_- = ad E_w (x) 1 + 1 (x) ad E_w, w = d - u, on pi+ = E_u (x) E_(-d): which combination of E_u (x) E_(-u) and
   E_d (x) E_(-d) comes out, per colour, per ring place, per cocycle representative.
2. Whether the orthogonal combination is killed by T_- and T_+.
3. Which of the package's rules on roots tell the two combinations apart.
4. What the tick does to the pair u ubar and to the two combinations, and with what period.

## Predicted BEFORE running

1. [E_w, E_u] = eps(w, u) E_d and [E_w, E_(-d)] = eps(w, -d) E_(-u), so
       T_- (E_u (x) E_(-d)) = eps(w, u) E_d (x) E_(-d) + eps(w, -d) E_u (x) E_(-u).
   The cocycle is bimultiplicative with eps(a, a) = (-1)^(|a|^2/2) = -1 on a root, so
       eps(w, u) eps(w, -d) = eps(w, u) eps(w, u + w) = eps(w, u)^2 eps(w, w) = -1
   for every colour, every ring place, every one of the 2^28 representatives, and in fact for every root w and every
   a with <a, w> = -1 (nothing here is special to the weak step). Prediction: the neutral member is
   u ubar - d dbar, relative sign -1, always. Under a coboundary E_a -> f(a) E_a, f(a) = (-1)^(a^T U a) is even
   (f(-a) = f(a)), so each pair state E_a (x) E_(-a) is itself unchanged: the sign is not a convention.
2. u ubar + d dbar is killed by T_- and T_+ (it is the doublet's piece of the invariant tensor sum E_a (x) E_(-a)).
3. Every rule that reads the summed vector (the whole rule; the summed kind) sees the zero vector for both pairs and
   cannot separate anything. Every rule that is a function of the single roots (the parts rules) is diagonal on the
   pairs, and a diagonal rule has the same mean on x + y and x - y; I expect mass(u ubar) = mass(d dbar) under parts
   (the sides of u and d exchanged), so no split either way. The one thing in the package that is not diagonal on the
   pairs is the bracket's meeting Omega: I expect, on the invariant form's scale (2 h^v Omega), -2 on each pair and -1
   between two pairs whose roots differ by a root, so for the colourless pairs of one ring place
       <pi0| 2 h^v Omega |pi0> = -3,   <omega| 2 h^v Omega |omega> = -5   (different; neither an eigenvector).
4. The tick turns the clock of two (T3 -> -T3), the clock of three (colour) and the ring of five (the place), and its
   lift keeps the invariant form, so eta(a) eta(-a) = +1: the pair u ubar of colour c at place k goes to a d dbar pair
   of another colour at another place with sign +1, period 30 for one pair, 10 colour-summed. So the tick does not
   keep a single family's pi0; summed over the ring, sum_k (u ubar - d dbar)_k is sent to minus itself (period 2) and
   sum_k (u ubar + d dbar)_k is kept (period 1). The neutral isovector is the odd mode of the clock of two.

## Results

All in `physics.observer.particles.neutral_partner`, held by `tests/observer/particles/test_neutral_partner.py`
(14 ok, 2 expected failures). Computed, exact integers and fractions.

1. The combination (`test_the_step_of_the_pi_plus_gives_u_ubar_minus_d_dbar`). For the dictionary's own pi+ and for
   every colour at every ring place (15 doublets), and for the 10 lepton doublets (nu, e):
       T_w (E_u (x) E_(-d)) = eps(w, u) E_d (x) E_(-d) + eps(w, -d) E_u (x) E_(-u),   eps(w, u) eps(w, -d) = -1.
   The neutral partner is u ubar - d dbar. Prediction held.
2. No convention (`test_the_sign_is_no_convention`). Over 24 drawn representatives of the cocycle (seed 2797) the
   single signs (eps(w, u), eps(w, -d)) take both values (+1, -1) and (-1, +1); the product is -1 every time. The
   coboundary between any two representatives is even, f(-a) = f(a), so E_a (x) E_(-a) is the same vector in each.
   Prediction held.
3. Every root (`test_every_roots_step_does_the_same`): the relative sign is -1 on all 13440 = 240 x 56 ordered pairs
   (w, a) with <a, w> = -1. Nothing is special to the weak step. Prediction held.
4. The other combination (`test_the_other_combination_is_killed_by_the_step_and_its_opposite`):
   T_w (u ubar + d dbar) = T_(-w) (u ubar + d dbar) = 0; T_w (neutral) = -+2 E_d (x) E_(-u), T_w^3 = 0; multiplets of
   three and of one. Charges +1, 0, -1 and 0, the PDG's charge states of the pion and of the omega
   (`test_target_the_pion_has_three_charge_states_and_the_omega_one`, green). Prediction held.
5. Colour (`test_the_colourless_pair_is_the_plain_sum_over_the_colours`): sum_c E_q (x) E_(-q) with all signs +1 is
   killed by all six gluon steps, for u and d at each place.
6. The two-photon count (`test_target_the_neutral_partners_two_photon_count_is_one`, green): sum over colours of
   coefficient x Q^2 on the machine's combination = 3 (4/9 - 1/9) = 1 = hadrons.pi0_count; on the other, 5/3. The
   weights 2 T3 of pi0_count are the step's signs.
7. The scheme's digits (`test_target_the_schemes_quarks_of_the_neutral_mesons_are_in_the_machines_combination`,
   green): pdg_mc.quarks(111) = d dbar and pdg_mc.quarks(223) = u ubar are each one of the two pairs of both
   combinations, with coefficients of one size.
8. Rules that read the sum (`test_the_rules_on_the_summed_vector_see_nought_for_both_pairs`): the whole rule, the
   summed kind: u + (-u) = d + (-d) = 0, sides (0, 0); the joined day too, by its linearity (CRY-NEW-565; not
   re-tested here). Rules that are a number on each pair
   (`test_the_rules_on_the_single_roots_are_numbers_on_each_pair`): the four parts rules; sides (u ubar, d dbar) =
   left ((18, 20), (20, 18)); left+gluons ((28, 30), (30, 28)); right ((12, 12), (14, 14)); dirac ((30, 32), (34, 32));
   the carriers' brightness is equal on u and d. A number on each pair has the mean (r(x) + r(y))/2 on x + y and on
   x - y: mass ratio 1 under every parts rule, 0/0 under the whole rule, against the measured 5.798
   (`test_target_the_pi0_and_the_omega_have_their_measured_masses`, expected failure).
9. The meeting (`test_the_brackets_meeting_tells_the_two_combinations_apart`):
       2 h^v Omega E_a (x) E_(-a) = -2 E_a (x) E_(-a) - sum_(b: <a, b> = 1, 56 roots) E_b (x) E_(-b) + Cartan part.
   On the colourless vectors of one ring place, Killing normalisation (h^v = 30):
       <Omega> = -1/20 on u ubar - d dbar,   -1/12 on u ubar + d dbar,   -1/15 on u ubar alone.
   Shares in Omega's parts (eigenvalues -1, -1/2, -1/5, 1/30, 0; the 1, 248, 3875, 27000, 30380):
       neutral partner   0,     1/20, 5/28, 9/28,    9/20
       other             3/124, 1/12, 1/7,  289/868, 5/12
   The neutral partner has no share in E8's invariant. Prediction held (-3 and -5 over 60).
10. The tick (`test_the_tick_takes_u_ubar_to_d_dbar_at_the_next_place`, `test_the_tick_keeps_the_two_combinations_apart`):
    eta(a) eta(-a) = +1 on all 240 roots; colourless u ubar at place k -> d dbar at k + 1 -> u ubar at k + 2; one
    pair of one colour has period 30, a colourless pair 10;
        w (u ubar - d dbar)_k = -(u ubar - d dbar)_(k+1),     w (u ubar + d dbar)_k = +(u ubar + d dbar)_(k+1);
    the singlet returns after 5 ticks, the neutral partner after 10 (minus itself after 5); round the ring the neutral
    partner has the tick's eigenvalue -1 (period 2), the singlet +1. Prediction held.
11. Not predicted, found (`test_the_right_handed_u_and_d_are_joined_by_a_root_of_the_kind_e`): the dictionary's
    right-handed u and d of one colour differ by a root too, the same root for the three colours, of the kind e
    (charge -1, weak isospin 0). Its step gives the same sign. The machine has two steps between u and d: the W root
    on the left-handed roots, an e root on the right-handed.

## Slips

- Predicted (point 3 of the predictions) that mass(u ubar) = mass(d dbar) under every parts rule. True for 'left'
  and 'left+gluons' (sides exchanged); false for 'right' ((12, 12) against (14, 14): 24 against 28) and 'dirac'. The
  conclusion (one mean on both combinations) does not need it and stands.
- Wrote a first test asserting that no root joins the right-handed u and d. It failed: see result 11. The test now
  states what is found.
- First draft of the tests read two found tables of shares from constants of the module; the numbers found are now
  in the test and the module holds none.
- `tick_on_pairs` first indexed with an array; fixed.

## Limits

- A meson is taken as a vector of pairs of root vectors in g (x) g and a root's step as the derivation on the product.
  The pair has no spin: u ubar - d dbar does not tell the pi0 from the rho0 (the scheme's 113 reads d dbar as 111 does),
  and u ubar + d dbar does not tell the omega from a pseudoscalar singlet.
- "No convention" means: in every representative of the cocycle, with E_a normalised by (E_a|E_(-a)) = -1. A
  rescaling E_a -> c_a E_a with c_a c_(-a) != 1 changes that form; the invariant statement is that the neutral partner
  has no share in sum_a E_a (x) E_(-a) and the other combination has.
- Omega's means and the tick's eigenvalues tell the combinations apart; neither is a mass. No mass rule of the package
  is defined on a combination of pairs other than as a mean.
- The ring's five places are used as they are; the dictionary's generations are four of them. Nothing was changed in
  the dictionary, no setting added.
- test_paper keeps two reds that are not this run's (chart_shake's expected failure is in no letter group and not in
  appendix B); paper/counts.tex was regenerated and so counts that one too (521 = 518 + 2 of this run + 1).

## What it implies for the dictionary (not acted on)

Evidence: (a) the step of the dictionary's own pi+ gives two pairs with a sign fixed by eps(w, w) = -1; (b) the tick
does not keep the single pair u ubar, it keeps each combination up to place and sign; (c) the meeting gives the two
combinations different means while every label-level rule gives them one. What would have to change: a HadronLabel
holding a signed combination of quark-entry tuples (pi0: u ubar - d dbar; omega: u ubar + d dbar), with
dictionary.roots and quark_content returning the pairs with their coefficients. Tests that would then turn green:
`test_target_the_dictionarys_pi0_is_the_neutral_partner_of_its_pi_plus` (this run);
`test_target_every_named_hadrons_quark_content_is_the_schemes` (test_one_dictionary) once it reads "the scheme's pair is
one of the hadron's pairs". `test_spin_and_strangeness_are_not_on_the_sides` (test_composites) would still hold for the
rules that are numbers on each pair. The mass target stays an expected failure until a rule acts between pairs.

## Record (draft; not written to the registry)

Title: The neutral partner of the pi+ is u ubar - d dbar by the bracket's own sign eps(w, w) = -1, in every
representative of the cocycle; u ubar + d dbar is the multiplet of one; the tick and the bracket's meeting tell the two
apart, no rule on roots does.

Statement: Computed, exact (run 2797; physics.observer.particles.neutral_partner; tests/observer/particles/
test_neutral_partner.py, 14 ok and 2 expected failures). NEW relative to CRY-NEW-532 (the dictionary's pi0 and omega
are one label, u ubar), CRY-NEW-387 (omega at the pi0's mass under every composition), CRY-NEW-524 (the algebra, the
cocycle a gauge, the meeting Omega, the tick's lift) and CRY-1938/1953 (sums of roots, no meson named): a meson as a
vector of pairs of root vectors, and a root's step on it. With w = d - u (a W root),
T_w (E_u (x) E_(-d)) = eps(w, u) E_d (x) E_(-d) + eps(w, -d) E_u (x) E_(-u) and eps(w, u) eps(w, -d) = eps(w, w) = -1:
on all 15 left-handed quark doublets, the 10 lepton doublets, 24 drawn representatives, and for every root w on all
13440 pairs. u ubar + d dbar is killed by T_w and T_(-w); charges of the two multiplets +1, 0, -1 and 0 (PDG's charge
states). The count N_c sum coefficient x Q^2 = 1 on the neutral partner (pi0 -> 2 gamma), 5/3 on the other. Rules that
read the summed vector see nought for both pairs; rules that add a number of each root have one mean on both
combinations (mass ratio 1 or 0/0 against the measured 5.798: expected failure). The meeting: <Omega> = -1/20 against
-1/12 (Killing normalisation), the neutral partner with no share in E8's invariant, the other with 3/124. The tick:
w (u ubar)_k = (d dbar)_(k+1); w (u ubar -+ d dbar)_k = -+(u ubar -+ d dbar)_(k+1); periods 10 and 5; round the ring
eigenvalues -1 and +1. Found beside it: the right-handed u and d of one colour are joined by one root of the kind e.

Status: computed. Open (a lead): the dictionary's pi0 and omega as signed combinations (expected failure
test_target_the_dictionarys_pi0_is_the_neutral_partner_of_its_pi_plus); a mass rule that acts between pairs; spin (the
pair does not tell pi0 from rho0); what the e-kind step between the right-handed u and d is.
