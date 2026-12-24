# The outline of the four levels

One outline for the note, the letter, the article and the book (order of 24 Dec). Every level has these seven sections in
this order; the levels differ only in depth. The note says each section in short; the letter carries the equations; the
article the derivations; the book everything, with the Lean statements of the old map beside the package's tests. What the
levels share word for word stands once, in `paper/common/`.

**Title.** *A Theory of Physics in Git: From Quarks to Water*;
subtitle *Counts and reflections put Einstein, Dirac, Schrödinger and Bell on one ladder*.

**How to read the claims.**

- A claim is listed only when it has a passing test in the package or a Lean record. A target the package does not
  reach is never a claim: it is an expected failure (`tests/targets.py`), listed in section 7 with its test.
- Status, never upgraded: **Lean** (a record with a Lean theorem); **computed exactly** (exact arithmetic or symbolic,
  the record says so); **computed** (the record says computed, without "exactly"); **computed in digits** (floating
  point or a comparison with a measured value); **put in** (a Setting of kind "put in" in `physics/config.py`);
  **borrowed** (a textbook law the code uses, a Setting of kind "borrowed"); **reading** (an interpretation, a Setting
  of kind "interpretation" or a record marked so).
- A test is written `<module under physics.tests>::<function>`, e.g. `laws.test_laws::test_CRY_088_dirac`. Every test
  named here was run on 15 Dec and passes (or, in section 7, returns its expected failure).
- Records are ids of `registry/results/crystal.jsonl` (`CRY-nnn`, `ONE-nnn`).
- Symbols, one meaning each in all four levels (15 Dec, from the letter's writers): $\theta$ the modem's latitude,
  $\vartheta$ E8's highest root, $\eta$ the rapidity ($u = \tanh\eta$), $\varphi$ the golden ratio, $r$ the isotropic
  radius, $R = r\psi^2$ the areal one, $b$ the frame vector, $\beta_d$ a brightness, $w$ for $1/R$ in the orbit equation.
- "Not yet tied" lists what a section wants to say but cannot yet: no passing test and no Lean record. Writers leave
  it out of the text or say it as open.

**Words.** The machine has ticks and rings, the modem has carriers, only an observer has clocks. Thirty ticks are a frame, a
hundred and twenty four frames. The one Hebrew letter is $\aleph$, the tick. The chronon and the holon are words without a
sign. The modem (modulation, demodulation, projection), the four null links, the dark sphere ("black hole" only when citing). Fields are
the far view of counts. A body is never in two places: two possibilities in the observer's grid.

---

## 1. From counting to particles

The tick $\aleph$, one turn of the nine reflections of affine $E_8$, is a steady direction and three rings of two, three and
five going round in one loop of thirty. The bits a root leaves sort the 240 roots into the standard model's multiplets and
charges; the rings are the forces; fused, they give trinification with $\sin^2\theta_W = 3/8$. Matter stands on three
places of the ring of five, where the anomalies add to nought (ONE-674).

**Claims:**

- The tick has order 30 on $E_8$ in all 256 orders of the nine and shifts the stack's level by the day sum. Lean
  CRY-053, CRY-1436. `test_paper::test_W_has_order_30_in_all_256_orders_CRY_246`,
  `test_paper::test_W_is_identity_on_E8_and_shifts_the_level_by_f_CRY_053_056`.
- Its characteristic polynomial is $\Phi_1\Phi_2\Phi_3\Phi_5$; it is $E_8$'s Coxeter element times the reflection of
  $E_9$'s node, Carter class $A_4 + A_2 + A_1$. Lean CRY-1633; computed CRY-1568.
  `machine.test_two_coxeter_elements::test_d_carter_class_of_the_tick`,
  `machine.test_two_coxeter_elements::test_a_the_tick_is_e8s_coxeter_element_times_the_reflection_of_e9s_node`.
- On its clocks $W = 1 \oplus \aleph_2 \oplus \aleph_3 \oplus \aleph_5$ (dimensions 1, 1, 2, 4, whole-number blocks), and $E_8$'s
  Coxeter element $c'$ is their tensor product $\aleph_2 \otimes \aleph_3 \otimes \aleph_5$ up to a whole-number change of basis: the tick's angles are the union of its
  clocks', the fused clock's their sums. Computed exactly.
  `machine.test_two_coxeter_elements::test_e_c_is_the_tensor_product_of_the_ticks_three_clocks`,
  `machine.test_two_coxeter_elements::test_e_angles_sum_against_union`,
  `machine.test_two_coxeter_elements::test_e_both_split_by_the_chinese_remainder_theorem`.
- A root's thirty bits are exactly a steady part and three carriers of period 2, 3, 5, on the $2 \times 3 \times 5$
  block of the day. Lean CRY-1649, CRY-1854.
  `machine.test_two_coxeter_elements::test_e_the_modems_carriers_read_w_on_1_2_3_5_and_c_on_30_alone`,
  `modem.test_modem::test_brightness_adds_to_two_and_steady_is_day_sum`,
  `modem.test_action::test_each_carrier_returns_after_its_period_with_whole_turns`.
- For the 180 roots with bits of size at most one the own time of a day is the number of empty ticks,
  $\sum_t \sqrt{1 - g_t^2} = E$. Lean CRY-1651.
- The chain of unification one root at a time: roots meeting none of $k$ chronons are $E_7, E_6, D_5, A_4,
  A_2 \times A_1$; five leave $SU(3)\times SU(2)$. Lean CRY-1684.
- The five: the tick carries exactly one set of five mutually meeting roots into itself (the five right-handed
  electrons); minus their sum is the day vector $b$, $Wb = b$, $\langle b, b\rangle = 30$. Lean CRY-1676, CRY-1685.
  `test_paper::test_day_vector_and_norm_CRY_056`.
- Seven classes of counts $(E, Q)$, $E + Q = 30$, each a union of whole multiplets, with twelve X and twenty neutral
  roots beside them; all 248 states are 99 multiplets. Lean CRY-1588, CRY-892; computed CRY-1509.
  `test_paper::test_classes_of_counts_2_6_60_52_60_50_10_CRY_1509`, `test_paper::test_who_sits_in_each_class_particles_CRY_1509`,
  `test_textbook_labels::test_every_root_has_a_textbook_name`.
- The charges are counts of bits: $Y = -(S_e + S_o)/6$, $T_3 = (S_e - S_o)/30$, $q = T_3 + Y$ on all 240 roots;
  colour is a ripple of period three. Lean CRY-1637, CRY-1638, CRY-1639.
  `test_textbook_labels::test_charge_is_weak_isospin_plus_hypercharge`, `test_textbook_labels::test_hypercharge_of_every_field`,
  `test_textbook_labels::test_quarks_are_colour_triplets_gluons_an_octet_leptons_colourless`,
  `modem.test_seesaw::test_the_charges_are_the_day_sums_and_momentum_their_cross_term`.
- One generation is the spinor sixteen; its charges cancel every anomaly. Lean CRY-013, CRY-012, CRY-109.
  `test_paper::test_charges_anomalies_and_weak_mixing_on_a_family_CRY_012_109_010`,
  `laws.test_laws::test_CRY_013_charges_of_one_generation`, `laws.test_laws::test_CRY_109_anomaly_cancellation`.
- Doublets and singlets, left and right hands, antiparticles as opposite roots; every swap of two names breaks the
  structure. Computed exactly. `test_textbook_labels::test_doublets_and_singlets_of_weak_isospin`,
  `test_textbook_labels::test_left_and_right_hands`, `test_textbook_labels::test_every_particle_has_its_antiparticle_and_the_photon_is_its_own`,
  `test_textbook_labels::test_every_swap_of_two_names_breaks_the_machine`.
- Three generations alike and a fourth apart. Lean CRY-809.
- The forces are the clocks: hypercharge on the steady clock ($b_1 = 6Y^2/5$), weak isospin on the clock of two,
  colour on the clock of three. Computed exactly ONE-252. `modem.test_forces::test_each_force_is_one_clock`.
- The one-loop coefficients counted on the roots are the textbook's. Computed exactly.
  `modem.test_unification::test_the_coefficients_from_the_roots_are_the_textbooks`.
- Trinification: the fused hour is the tick's hour times three turns of three; the family $A_2$'s centraliser is
  $E_6$; the roots split as $E_6$, the family and six 27s; each family is one weight and one 27. Computed ONE-404.
  `machine.test_trinification::test_the_fused_hour_is_the_ticks_hour_times_three_turns`,
  `machine.test_trinification::test_the_family_a2s_centraliser_is_e6`,
  `machine.test_trinification::test_the_roots_split_as_e6_the_family_and_six_twenty_sevens`,
  `machine.test_trinification::test_each_family_is_one_weight_and_one_twenty_seven`.
- Hypercharge lies in the weak and right $A_2$ (weak part $1/3$, right part $4/3$ of $|T_3|^2$), so where the
  couplings are equal $\sin^2\theta_W = 3/8$; the same $3/8$ from the hub at full symmetry. Lean CRY-010; computed
  ONE-404. `machine.test_trinification::test_hypercharge_lies_in_the_weak_and_right_a2`,
  `machine.test_trinification::test_the_weak_angle_where_the_couplings_are_equal_is_three_eighths`,
  `laws.test_laws::test_CRY_010_hub_three_eighths`.
- The tick's half turn is the reflection in the W root. Computed exactly.
  `machine.test_two_ticks::test_the_ticks_half_turn_is_the_reflection_in_the_w_boson`.

Count: 17 claims.

**Key equations:**

$$W = s_0\,c', \qquad W^{30} = 1 \text{ on } E_8, \qquad \chi_W = \Phi_1\Phi_2\Phi_3\Phi_5, \qquad W = 1 \oplus \aleph_2 \oplus \aleph_3 \oplus \aleph_5,\quad c' \simeq_{\mathbb Z} \aleph_2 \otimes \aleph_3 \otimes \aleph_5$$

($c'$ the eight reflections of $E_8$ in the tick's order, a Coxeter element of $E_8$ with polynomial $\Phi_{30}$; $s_0$ the
reflection of $E_9$'s node; $\simeq_{\mathbb Z}$ conjugate by a whole-number matrix of determinant $\pm1$.)

$$g_t(a) = \langle W^t a, \theta\rangle, \qquad Y = -\frac{S_e + S_o}{6}, \quad T_3 = \frac{S_e - S_o}{30}, \quad q = T_3 + Y$$

$$\sin^2\theta_W = \frac{|T_3|^2}{|T_3|^2 + |Y_{\rm weak}|^2 + |Y_{\rm right}|^2\, g_L^2/g_R^2} \;\xrightarrow{\;g_L = g_R\;}\; \frac{1}{1 + \frac13 + \frac43} = \frac38$$

**Depth by level:**

- Note: one paragraph: one tick of nine reflections sorts the 240 roots into the standard model's multiplets and
  charges, by counts of bits; its three clocks are the forces; fused they give trinification and $3/8$.
- Letter: the tick and its polynomial, the five and the day vector, the table of seven classes, the charges as counts,
  the clocks as forces, trinification and $3/8$.
- Article: the chain of unification root by root, the proofs of the classes, the carriers by the Chinese remainder
  theorem, the fused clock and its fifteen neighbours, why $3/8$; the census of 248.
- Book: all of it, with the old map's Lean on the hub, the ten objects, the turn of four, the braid, the lifted turn,
  generations on the ring.

**Old text to reuse:**

- Current: `book/the-day-thirty-ticks-kinds-and-charges/day-of-thirty.tex`, `classes-of-counts.tex`, `five-chi.tex`,
  `kind-of-a-root.tex`, `charges-as-counts.tex`, `hypercharge.tex`, `w-hand-over.tex`;
  `book/the-chronon/storeys-under-chi.tex`; `book/the-roots-of-e8-what-the-chronon-passes/census-of-e8.tex`;
  `book/generations/one-generation.tex`, `three-and-a-fourth.tex`; `book/modulation-bits-in-a-wave-out/four-waves.tex`;
  `book/the-tick-one-loop-of-nine-reflections/tick-taken-apart.tex`, `ticks-and-events.tex`.
- Stale: `book/the-day-thirty-ticks-kinds-and-charges/turn-three-clocks.tex` (13 Dec): has the clocks, not the tensor
  product $c = \aleph_2 \otimes \aleph_3 \otimes \aleph_5$ nor trinification (ONE-404, 15 Dec) nor the forces as clocks
  (ONE-252, 14 Dec). `book/the-roots-of-e8-what-the-chronon-passes/cuts-of-e8.tex` names trinification as a cut
  only. `book/generations/generations-on-a-ring.tex` (13 Dec): lacks the family triangle seen from the side and the
  rolling (ONE-405, 422, 425, 15 Dec).

**Notes for the book:** "Cite the affine Coxeter literature in day-of-thirty.tex": the spectrum
$\Phi_1\Phi_2\Phi_3\Phi_5$ and order 30 at every ordering are classical (the Coxeter polynomial of an extended Dynkin
diagram, $(x-1)^2\,\nu_2\nu_3\nu_5$ for affine $E_8$; Happel; Dlab and Ringel; Lenzing and de la Peña; Carter 1972 for
the class $A_4 + A_2 + A_1$; Bourbaki for the conjugacy of Coxeter elements of a tree; Kostant 1959). Keep as ours: the
seven classes as unions of whole standard-model multiplets.

**Not yet tied:** none of the abstract's sentences here. (The old labels' $\sin^2\theta_W$ running to $M_Z$ is not
claimed; the clocks' order of the couplings' meetings is an expected failure, section 6.)

---

## 2. Energy, momentum and mass

The squares of the bits on even and on odd ticks, $p_+$ and $p_-$: $E = p_+ + p_-$, $p = p_+ - p_-$, $m^2 = 4p_+p_-$, each
fixed by the charges (ONE-637). One angle, $\delta = m^2/4E^2 = 2/9$ for the electron; staying and stepping by it is Koide's
formula (ONE-654, 655, 666, 681). The proton is the electron turned over (ONE-669, 713). The quarks' ratios are missed by two to
sixteen per cent (ONE-706, 707). The source is `paper/common/*.tex` and `paper/article/2-energy-momentum-mass.tex`, one text for
every level. The claims below are those of the earlier routes; the book keeps them whole.

**Claims:**

- The family cycle $P$ (the fused hour on the three family weights) is a turn of three. Computed exactly.
  `particles.test_koide_table::test_the_family_cycle_is_a_turn_of_three`.
- Every Hermitian $3 \times 3$ table commuting with $P$ is a circulant $d\,1 + cP + \bar c P^{-1}$: Koide's form,
  $\sqrt{m_k} = d + 2|c|\cos(\arg c + 2\pi k/3)$. Computed exactly ONE-412.
  `particles.test_koide_table::test_a_hermitian_table_commuting_with_the_cycle_is_a_circulant`,
  `particles.test_koide_table::test_the_modes_and_the_eigenvalues`.
- $Q = \mathrm{tr}\,T^2/(\mathrm{tr}\,T)^2 = (1 + 2|c|^2/d^2)/3 = (1 + \text{moving}/\text{staying})/3$: Koide's $2/3$
  is staying equal to moving. Computed exactly ONE-412. `particles.test_koide_table::test_the_circulant_law`,
  `particles.test_koide_table::test_koide_is_equipartition_of_staying_and_moving`.
- An event of two at half share is a Hermitian involution, $s^2 = 1/2$; three events round the cycle sum to
  $1 + s(uP + \bar uP^{-1})$, $|c|/d = 1/\sqrt2$, $Q = 2/3$ for every phase; the same table as the family triangle's
  centre and arm. Lean CRY-664, CRY-731; computed exactly ONE-412; the choice of this table is a reading
  (`family_root_table = "events"`). `particles.test_koide_table::test_an_event_of_two_is_a_hermitian_involution_at_half_share`,
  `particles.test_koide_table::test_three_events_of_two_are_the_centre_and_arm_table`,
  `particles.test_koide_table::test_the_centre_and_arm_table_is_koides`, `test_paper::test_koide_two_thirds_for_every_phase_CRY_664`.
- The phase: $\arg c = \alpha\omega = (1 - u^2)/4$ at the joined pairs' $|u|$, $2/9$ for the leptons ($|u| = 1/3$),
  taken in radians (the reading of a count as an arc, BOT-126). Computed exactly ONE-375, ONE-412.
  `particles.test_koide_table::test_the_phase_is_the_side_share_product_in_radians`, `test_paper::test_share_product_two_ninths_iff_u_is_one_third_CRY_1288_1508`.
- The package's Dirac table is this circulant without its diagonal ($d = 0$, $\arg c = $ a twelfth of the turn).
  Computed exactly. `particles.test_koide_table::test_the_dirac_table_is_the_circulant_without_diagonal`.
- Target hit: Koide's $Q$ and Brannen's phase of the measured charged leptons, and $m_\mu/m_e$, $m_\tau/m_\mu$ within
  $10^{-3}$, from the table, no $r$ put in. Computed in digits ONE-412.
  `particles.test_koide_table::test_T1_koides_q_for_the_charged_leptons`,
  `particles.test_koide_table::test_T2_brannens_phase_for_the_charged_leptons`,
  `particles.test_koide_table::test_T3_the_lepton_mass_ratios`.
- The tau mass from Koide's $2/3$ with the electron and muon, within one error. Computed in digits CRY-843.
  `laws.test_established::test_H_096_koide_tau_prediction_2026`.
- The quarks, what colour did: the hour turns colour alone ($C$); tables commuting with family and colour span nine
  $P^aC^b$; on the colour singlet any such table is again a circulant; moving through colour adds nothing to the
  moving part, and the half share caps $|c|/d \le 1/\sqrt2$; without colour every construction gives the lepton table
  back. Computed exactly ONE-413. `particles.test_colour_table::test_the_colour_cycle_is_a_turn_of_three_at_every_family`,
  `particles.test_colour_table::test_the_commutant_of_family_and_colour`, `particles.test_colour_table::test_the_colour_singlet_carries_a_circulant`,
  `particles.test_colour_table::test_the_rise_of_c_over_d_through_colour`, `particles.test_colour_table::test_the_half_share_caps_c_over_d_on_the_singlet`,
  `particles.test_colour_table::test_every_construction_gives_back_the_lepton_table`, `particles.test_colour_table::test_T4_the_leptons_unchanged`.
- What the clock of two did: it is the reflection in the W root, fixes every right-handed root, has the up quarks even
  and the down quarks and leptons odd; each Dirac row joins one mode of the doublet; the root table is not a step of it
  (why $\sqrt m$); the tables' invariant $-1$ does not follow it; the hand lives on the clock of five. Computed exactly
  ONE-413. `particles.test_colour_table::test_the_clock_of_two_is_the_reflection_in_the_w_root`,
  `particles.test_colour_table::test_the_lifted_clock_of_two_has_up_even_and_down_odd`,
  `particles.test_colour_table::test_each_dirac_row_joins_one_mode_of_the_doublet`,
  `particles.test_colour_table::test_the_root_table_is_not_a_step_of_the_clock_of_two`,
  `particles.test_colour_table::test_the_minus_one_is_not_the_clock_of_two`,
  `particles.test_colour_table::test_the_hand_lives_on_the_clock_of_five`.
- The quarks' ask, kept as a guide only: the $(|c|/d, \delta)$ the measured quark triples ask at one scale. Computed in
  digits. `particles.test_colour_table::test_the_measured_asks_are_a_guide_only`. (The ask itself is not reached:
  section 6, group A.)

Count: 11 claims.

**Key equations:**

$$T = d\,1 + c\,P + \bar c\,P^{-1}, \qquad \sqrt{m_k} = d + 2|c|\cos\!\Big(\delta + \frac{2\pi k}{3}\Big), \qquad Q = \frac{1 + 2|c|^2/d^2}{3} = \frac{1 + \text{moving}/\text{staying}}{3}$$

$$H_{12} + H_{23} + H_{31} = 1 + s\,(uP + \bar u P^{-1}),\quad s^2 = \tfrac12 \ \Rightarrow\ Q = \tfrac23$$

$$\delta = \alpha\omega = \frac{1 - u^2}{4} = \frac29 \quad (|u| = \tfrac13)$$

**Depth by level:**

- Note: one paragraph: the cycle forces Koide's form, $2/3$ is staying equal to moving, three events of two with the
  phase $2/9$ give the lepton ratios; the quarks are not reached.
- Letter: the three equations, the lepton ratios against measured, one sentence on what colour and the clock of two
  did and did not do.
- Article: the circulant by the commutant, the event of two, the phase from the joined pairs, the comparison with
  PDG; the colour table on nine cells and the clock of two in full; the rolling and the wheel as routes that failed.
- Book: all of it, with the old map's Lean (CRY-664, 731, CRY-347's parts), the Dirac tables, mixing, the up type.

**Old text to reuse:**

- Current in part: `book/particle-physics-the-masses/lepton-masses.tex` (13 Dec): the events of two and the phase
  $2/9$ (CRY-664, 731, 843) stand; `mass-joins-two.tex`, `up-type.tex`, `mixing.tex`.
- Stale: `lepton-masses.tex` lacks the circulant forced by the cycle, staying equal to moving and the target hits
  (ONE-412, 15 Dec); the colour table (ONE-413, 15 Dec) is in no book section; `generations-on-a-ring.tex`
  (13 Dec) lacks the wheel and the rolling (ONE-407, 425).

**Notes for the book:** "Title and subtitle": Koide's $2/3$ and the tau mass from it as a relation among constants;
$\alpha$ and $\sin^2\theta_W$ at $M_Z$ open (a letter of its own if $\alpha$ is reached).

**Not yet tied:** none of the abstract's sentences here (the quark masses are section 6).

---

## 3. The modem and spacetime

The Dynkin diagram of $E_8$ continued node by node; the form's determinant $9 - n$ and its three regimes; the modem at
$E_9$, where counts become a rapidity; signature $(3,1)$ at $E_{12}$ on four null links, and Dirac's mass shell on them.

**Claims:**

- The first $n$ nodes give $E_n$; $\det C(E_n) = 9 - n$ from $n = 3$ (det 1, 2, 4 for $E_0$, $E_1$, $E_2$). Lean
  CRY-1346, CRY-1437 ($n = 6$ to $12$); computed exactly ONE-336 ($n = 3$ to $16$).
  `test_paper::test_det_of_En_is_9_minus_n_CRY_1346_1437`, `e8.test_series_overview::test_det_of_the_form_is_nine_minus_n_from_e3`.
- Three regimes: positive definite to $E_8$, degenerate at $E_9$ (one null direction $\delta$), Lorentzian from
  $E_{10}$; the Coxeter element turns (finite order), shears, then stretches. Lean CRY-1437; computed exactly
  ONE-336. `observer.test_series_overview_observer::test_the_form_is_positive_then_degenerate_then_lorentzian`,
  `modem.test_series_overview_modem::test_the_coxeter_element_turns_then_shears_then_stretches`,
  `e8.test_series_overview::test_roots_finite_to_e8_then_infinite_and_imaginary`.
- The storeys below the holon: $E_0$ holds only $1$; what each of $E_1 \dots E_7$ gives first (shares, clocks,
  $\varphi$ at $E_4$, $\sqrt2$, $\sqrt3$ at $E_5$). Computed exactly ONE-385, ONE-386.
  `test_storeys_below::test_e0_cannot_hold_higher_durations_or_tick_laws`,
  `e8.test_first_numbers::test_where_each_square_root_is_first_built`,
  `e8.test_series_overview::test_the_one_gives_every_quantity_one`.
- Every root of $E_8$ is an image of the chronon (one root and its opposite) under the reflections. Lean CRY-036.
- The modem's identities: $u = \omega - \alpha = \sin\theta = \tanh\varphi$, $N = \alpha/\omega = e^{-2\varphi}$,
  $\psi^2 = (2\omega)^2$, $N\psi^2 = 4\alpha\omega = \cos^2\theta$. The algebraic ones hold over any field. Lean CRY-1583; computed CRY-1508.
  `test_paper::test_hinge_identities_CRY_1508`, `test_paper::test_coxeter_polynomial_and_the_one_function_through_nine_CRY_1508`.
- The amplitude $\sqrt\alpha + i\sqrt\omega = e^{i\lambda}$, its square $i e^{i\theta}$. Lean CRY-1313.
- Velocities add as rapidities add, clock rates multiply. Lean CRY-1352, CRY-1356.
  `test_paper::test_dictionary_redshift_velocity_heat_walk_bell`.
- The transcendentals ($\pi$, $e$, $\ln 2$) enter at the projection, not on any storey. Computed exactly.
  `modem.test_first_numbers_modem::test_the_transcendentals_enter_at_the_projection`,
  `modem.test_series_overview_modem::test_the_projection_brings_pi_and_logarithms`.
- The complement of $E_8$ in $E_n$ has signature $(n - 9, 1)$: $(3,1)$ at $E_{12}$. Lean CRY-130, CRY-1598;
  computed CRY-1511. `laws.test_laws::test_CRY_130_three_directions_one_time`,
  `test_paper::test_complement_is_U_plus_A_signature_n_minus_9_1_CRY_1511`, `observer.test_series_overview_observer::test_what_lives_at_e12`.
- It is spanned by $n - 8$ null links with mutual products $-1$; at $E_{12}$ their sum $w$ has $\langle w,w\rangle = -12$
  and the three pairings $x, y, z$ have length 4, all perpendicular. Lean CRY-1599, CRY-1692, CRY-531.
  `test_paper::test_n_minus_8_null_links_with_mutual_product_minus_1_CRY_1512`,
  `test_paper::test_observer_time_squared_minus_12_at_E12_CRY_1512`.
- Four roots with all mutual products $-1$ need a Lorentzian complement: first at $E_{12}$. Lean CRY-1691; computed
  CRY-1619.
- Every vector of $E_{12}$ is one of $E_8$ plus a whole combination of the four links, lengths adding. Lean CRY-1656.
- The tick on $E_8 \oplus L_4$ is one isometry of $E_{12}$: $T_j n_k = n_k + n_j + \theta$ for $k \ne j$. Lean CRY-1057;
  computed ONE-235, ONE-236, ONE-237. `modem.test_e12_tick::test_it_sends_the_other_links_to_n_k_plus_n_j_plus_theta`,
  `modem.test_e12_tick::test_it_keeps_e12s_form_and_moves_a_place_by_g_plus_s`,
  `modem.test_e12_tick::test_one_tick_three_forms_machine_modem_observer`.
- A step that turns the links into one another exists for 1, 2, 4, 8 links only: $1+1$ at $E_{10}$, $3+1$ at
  $E_{12}$, $7+1$ at $E_{16}$. Lean CRY-877, CRY-1608, CRY-908.
- Dirac's mass shell on the four links: the walk's four turns generate $Cl(1,3)$ and $\cos\Omega = \cos m\cos\phi$
  on every band. Lean CRY-088. `laws.test_laws::test_CRY_088_dirac`.
- Klein–Gordon's shell $\Omega^2 = m^2 + |k|^2/4$ to fourth order in the link momenta. Lean CRY-089.
  `laws.test_laws::test_CRY_089_klein_gordon_mass_shell`.
- Light at half a cube side a step (Lieb–Robinson cone); Lorentz boosts keep $|x|^2 - \tfrac34 T^2$; the walk's first
  departure from Lorentz is at fourth order. Lean CRY-065, CRY-075, CRY-168. `laws.test_laws::test_CRY_065_light_cone`,
  `laws.test_laws::test_CRY_075_lorentz_transformations`, `laws.test_laws::test_CRY_168_lorentz_violation_on_a_net`.
- Above $E_{12}$: Minkowski kinematics on $k = n - 8$ links in $d = n - 9$ directions, and why only $d = 3$ holds the
  standard constants. Computed ONE-388, ONE-390. `spacetime.test_higher::test_link_kinematics_and_light_speed_in_d_space_directions`,
  `spacetime.test_higher::test_d_equals_3_uniqueness_cannot_be_above_e9`.

Count: 18 claims.

**Key equations:**

$$\det C(E_n) = 9 - n, \qquad \text{positive} \ (n \le 8),\ \text{degenerate}\ (n = 9),\ \text{Lorentzian}\ (n \ge 10)$$

$$u = \frac{Q - E}{Q + E} = \omega - \alpha = \sin\theta = \tanh\varphi, \qquad N = \frac{\alpha}{\omega} = e^{-2\varphi}, \qquad N\psi^2 = 4\alpha\omega = \cos^2\theta$$

$$\langle n_i, n_j\rangle = -1\ (i \ne j),\quad \langle n_i, n_i\rangle = 0, \qquad \langle w, w\rangle = -12,\quad \langle x,x\rangle=\langle y,y\rangle=\langle z,z\rangle = 4;\qquad \cos\Omega = \cos m\,\cos\phi$$

**Depth by level:**

- Note: one paragraph: one diagram, three regimes (circle, line, hyperbola); the modem turns a ratio of counts into a
  rapidity; at twelve nodes spacetime is what stands perpendicular to $E_8$. The three-row table $E_8$ / $E_9$ / $E_{12}$.
- Letter: the three equations; the table of regimes; the four links and why three and one; the walk's shell.
- Article: the derivations: the determinant by the Coxeter polynomial, the inertia by congruence, the modem's
  identities both ways, the complement $U \oplus A_{n-10}$, the tick as one matrix on $E_8 \oplus L_4$, the walk and its
  limits, the step of Radon and Hurwitz.
- Book: everything above plus the storeys one by one ($E_0$ to $E_{16}$), the old map's Lean (CRY-1346, 1437, 1583,
  1598, 1599, 1656, 1691, 1692, 877, 1608, 908, 088, 089, 065, 075, 168), the storeys above (stretch, growth of words).

**Old text to reuse:**

- Current: `book/e9-the-modem-from-counting-to-measuring/the-hinge.tex`, `coxeter-above-e8.tex`;
  `book/spacetime-e10-to-e12/space-time.tex`, `null-links.tex`, `chi-that-all-meet.tex`, `storeys-with-a-step.tex`,
  `lorentz.tex`; `book/matter-on-the-four-links/mass-shell.tex`; `book/the-chronon/chi.tex`, `chi-and-its-opposite.tex`.
  (No book file carries a `\fromspine` mark; all were last edited 11 to 13 Dec.)
- Stale: `book/the-storeys-above/turn-above-e8.tex` (13 Dec) and `book/a-frame-the-holon/one-e8-at-every-place.tex`
  (13 Dec): the tick as one isometry of $E_8 \oplus L_4$ with its full off-diagonal block (ONE-235 to 237, 14 Dec)
  is not in them; the E series as one table $E_0$ to $E_{16}$ (ONE-336, 14 Dec) and the storeys below the holon
  (ONE-385, 401) are in no book section. `e9-.../the-hinge.tex` and `opening.tex` use the old word "hinge" for the
  modem: rename in the rewrite.

**Notes for the book:** "The universe is one matrix" with its correction: the tick as one block matrix on
$E_8 \oplus L_4$, $T_j = \begin{pmatrix} W & \theta(1 - e_j)^T \\ n_j\theta^T G W & I + n_j(1 - e_j)^T\end{pmatrix}$,
the modem the off-diagonal block of rank one (write the full one; the earlier $0$ and $1$ were a restriction).
"The cube of physics, and $c$ as the unit" (light is the unit, as a full turn is $2\pi$; in-between speeds only as the
modem's reading $v = u = \omega - \alpha$). The ladder of reflections as the abstract's first point (one reflection a
rung, $E_8 \to E_9 \to E_{12}$; symmetry here is the reflection group of a root system, not an invariance of a
Lagrangian), and the projection named as not a reflection but the observer's reading.

**Not yet tied:** none of the abstract's sentences here.

---

## 4. Gravity

The modem's shares read as a clock $N = \alpha/\omega$ and a ruler $\psi^2 = (2\omega)^2$ give Schwarzschild's metric in
isotropic form, light bending, the perihelion and Tolman's law. Clausius on every local horizon gives Einstein's
equations with $8\pi G$. The count's own temperature at the dark sphere is Hawking's; it evaporates in $5120\pi M^3$ and
its radiation follows Page's curve.

**Claims:**

- With $u = M/2r$ harmonic outside a source, clock and ruler give Schwarzschild's metric in isotropic coordinates.
  Lean CRY-188, CRY-1668, CRY-1700. `laws.test_laws::test_CRY_188_schwarzschild_from_the_shares`,
  `test_paper::test_gravity_clock_ruler_and_schwarzschild_CRY_188`.
- Newton's gravity for a slow body, and Newton's force between two bodies of any masses. Lean CRY-083, CRY-833.
  `laws.test_laws::test_CRY_083_newtons_gravity`.
- Light bending $4M/b$, twice the clock alone, on an actual ray. Lean CRY-086, CRY-815.
  `laws.test_laws::test_CRY_086_light_bending`, `test_paper::test_numeric_check_light_bending_4M_over_b_CRY_086_815`.
- The perihelion advance $6\pi M/p$ for any eccentricity; bound orbits solve the geodesic equations. Lean CRY-144,
  CRY-1669, CRY-1592. `laws.test_laws::test_CRY_144_perihelion_advance`, `test_paper::test_numeric_check_perihelion_6_pi_M_over_p_CRY_144`.
- Redshift, Shapiro delay, $\gamma = \beta = 1$, the geodesic equation, weight equals inertia, the equivalence
  principle, Einstein's equations at rest with a source. Lean CRY-084, CRY-085, CRY-087, CRY-076, CRY-160, CRY-174,
  CRY-069. `laws.test_laws::test_CRY_084_gravitational_redshift`, `laws.test_laws::test_CRY_085_shapiro_delay`,
  `laws.test_laws::test_CRY_087_ppn_parameters`, `laws.test_laws::test_CRY_076_geodesic_equation_from_the_shares`,
  `laws.test_laws::test_CRY_160_weight_equals_inertia`, `laws.test_laws::test_CRY_174_the_equivalence_principle`,
  `laws.test_laws::test_CRY_069_einstein_at_rest_scalar_curvature`.
- Tolman's law: a static field is in equilibrium exactly when $T\,N$ is constant. Lean CRY-111.
  `laws.test_laws::test_CRY_111_tolmans_law`.
- The dark sphere: the clock stops, $N = 0$, exactly where $\alpha = 0$, at $R = 2M$; counts are never negative, so
  no pair of counts has $u > 1$ and the chart's inside is the outside again. Lean CRY-739, CRY-1593, CRY-1259.
  `spacetime.test_horizons::test_the_clocks_stop_is_the_crowds_heat_death`.
- Surface gravity $\kappa = 1/(4M)$ from the clock; outgoing light peels off at $\kappa$. Lean CRY-791.
  `spacetime.test_horizons::test_hawking_surface_gravity_from_the_clock`, `spacetime.test_horizons::test_hawking_outgoing_light_peels_at_kappa`.
- Jacobson: $\delta Q = T\,dS$ on a local horizon, with Unruh's $T = \kappa/2\pi$ and $S = A/4$ from the net's shell
  counts, forces $R_{ab}k^ak^b = 8\pi G\, T_{ab}k^ak^b$; null directions force a multiple of the metric; Bianchi fixes it
  up to $\Lambda$; $\Lambda$ is de Sitter's. Computed ONE-411; Jacobson's principle borrowed
  (`law_clausius_local_horizon`). `spacetime.test_jacobson::test_clausius_on_a_local_horizon_gives_eight_pi_G`,
  `spacetime.test_jacobson::test_einstein_from_horizons`, `spacetime.test_jacobson::test_bekenstein_quarter_from_the_shell_counts`,
  `spacetime.test_jacobson::test_null_directions_force_a_multiple_of_the_metric`, `spacetime.test_jacobson::test_bianchi_fixes_f_up_to_lambda`,
  `spacetime.test_jacobson::test_lambda_is_de_sitters_horizon`, `spacetime.test_jacobson::test_dust_ball_to_first_order`.
- Hawking's temperature $T_H = \kappa/2\pi = 1/(8\pi M)$ from the crowd's count along outgoing light; the spectrum is
  thermal; Unruh's reader and Tolman at the stop. Computed ONE-409.
  `spacetime.test_evaporation::test_hawking_temperature_from_the_crowds_count`,
  `spacetime.test_horizons::test_hawking_thermal_spectrum_is_the_crowds_share`,
  `spacetime.test_horizons::test_unruh_reader_weight`, `spacetime.test_horizons::test_unruh_tolman_at_the_clocks_stop`.
- Bekenstein–Hawking $S = A/4$; Gibbons–Hawking for de Sitter. Computed ONE-411.
  `spacetime.test_horizons::test_bekenstein_hawking_area_over_four`, `spacetime.test_horizons::test_gibbons_hawking_de_sitter_against_the_count`.
- Evaporation: Stefan–Boltzmann from whole counts, luminosity $1/(15360\pi M^2)$, lifetime $5120\pi M^3$ (photons
  only, geometric optics), negative heat capacity, Zurek's $4/3$. Computed ONE-409.
  `spacetime.test_evaporation::test_stefan_boltzmann_from_the_crowds_whole_counts`, `spacetime.test_evaporation::test_hawking_luminosity`,
  `spacetime.test_evaporation::test_hawking_lifetime_is_the_cube_of_the_mass`,
  `spacetime.test_evaporation::test_old_map_CRY_082_negative_heat_capacity_and_the_cubic_decay`,
  `spacetime.test_evaporation::test_zurek_the_radiations_entropy_is_four_thirds_of_the_spheres_loss`.
- Page's curve: the radiation's entropy rises, turns when half the bits have left (Page time $M = M_0/\sqrt2$) and falls
  to nought; Page's average entropy exact on small counts; demodulation is lossless on the roots. Computed ONE-409.
  `spacetime.test_evaporation::test_page_curve_over_the_evaporation`, `spacetime.test_evaporation::test_page_curve_turns_at_half_the_bits`,
  `spacetime.test_evaporation::test_page_average_entropy_exact_on_small_counts`,
  `spacetime.test_horizons::test_page_demodulation_is_lossless_on_the_roots`.
- One shared turn: every $2\pi$ of the horizon laws is the one Setting `turn`. Computed ONE-400.
  `spacetime.test_horizons::test_the_turn_is_one_shared_object_in_every_horizon_law`.
- In $d \ge 3$ directions the shares give Tangherlini's metric. Computed ONE-388.
  `spacetime.test_higher::test_tangherlini_schwarzschild_from_modem_shares_for_d_ge_3`.

Count: 15 claims. Rests on a reading, counted once: the shares read as a clock and a ruler (two working rules,
CRY-640, adopted; no test states it, it is the premise of the claims above). (The old named records CRY-082 Hawking temperature, CRY-176 evaporation and CRY-179 the Page curve
stay open in the registry: their old-map statements are checked on the package's objects by
`spacetime.test_evaporation::test_old_map_CRY_082_negative_heat_capacity_and_the_cubic_decay`,
`::test_old_map_CRY_176_fluxes`, `::test_old_map_CRY_179_pure_total_and_hayden_preskill`,
but no Lean theorem on the package's objects closes them. Do not call them Lean.)

**Key equations:**

$$ds^2 = -N^2dt^2 + \psi^4\,(dx^2+dy^2+dz^2), \qquad N = \frac{1-u}{1+u},\ \ \psi = 1+u,\ \ u = \frac{M}{2r}; \qquad \text{bending } \frac{4M}{b},\quad \Delta\varpi = \frac{6\pi M}{p}$$

$$\delta Q = T\,dS,\ \ T = \frac{\kappa}{2\pi},\ \ S = \frac A4 \ \Longrightarrow\ G_{ab} + \Lambda g_{ab} = 8\pi G\,T_{ab}$$

$$\kappa = \frac1{4M},\quad T_H = \frac{1}{8\pi M},\quad P = \frac{1}{15360\pi M^2},\quad t_{\rm ev} = 5120\pi M_0^3,\quad M_{\rm Page} = \frac{M_0}{\sqrt2}$$

**Depth by level:**

- Note: one paragraph: the shares read as a clock and a ruler give Schwarzschild and the classical tests; Clausius on
  every local horizon gives Einstein's equations; at the dark sphere Hawking, evaporation, Page. The four-column table's
  Einstein and Newton columns stand here.
- Letter: the metric, $N = 0 \iff \alpha = 0$, the classical tests as formulas, Jacobson's chain in four lines, Hawking's
  temperature, the lifetime and Page's curve, each with its record.
- Article: the derivations: harmonic $u$ to the metric, the geodesic and its first integrals, bending and perihelion,
  Tolman; Raychaudhuri, null directions, Bianchi, $\Lambda$; the crowd's count along outgoing light; the fluxes and the
  Page curve; what is borrowed (Jacobson's principle, the metric form) and what stays open (section 6).
- Book: all of it, with the old map's Lean (CRY-188, 1668, 1669, 1700, 1592, 083, 833, 086, 815, 144, 084, 085, 087,
  076, 160, 174, 069, 111, 739, 1593, 1259, 791), the steady count, two bodies at first post-Newtonian order, the
  charged body, Newton's constant.

**Old text to reuse:**

- Current: `book/gravitation/schwarzschild.tex`, `chain-to-schwarzschild.tex`, `steady-count.tex`,
  `tests-of-gravity.tex`, `equivalence.tex`, `newtons-force.tex`, `einstein-beyond-rest.tex` (rename "black sphere" to
  the dark sphere where it occurs).
- Stale: `book/gravitation/dark-holes.tex` (13 Dec): it stops at the lapse and the area; Hawking's temperature from the
  crowd, the evaporation and Page's curve (ONE-409, 15 Dec) and Jacobson (ONE-411, 15 Dec) are in no book
  section; its title says "black sphere". `book/thermodynamics/crowd-temperature.tex` (13 Dec): the crowd's temperature
  without Hawking. `book/gravitation/newtons-constant.tex` (11 Dec): check against the turned frame of the cube (notes
  for the book) before reuse. `book/gravitation/opening.tex` says "black sphere".

**Notes for the book:** "The cube of physics": the horizon corner $\hbar\,G\,k_B$ (Bekenstein–Hawking's $1/4$, the $2\pi$
of Unruh and Hawking, Einstein's $8\pi G$ as the diagonals' pure numbers); the empty corner $G\,\hbar$ (a quantum body in
gravity) as the next target.

**Not yet tied:** none of the abstract's sentences here.

---

## 5. Quantum

Read at a meeting, the modem gives Born's rule and Bell's correlation; the walk on the four links gives Dirac and
Schrödinger; hydrogen's levels are the electron's mass read through the modem.

**Claims:**

- The tick keeps only the sum of squares; on $E_8$'s 120 root lines (2025 frames of eight) every reading with the same
  sum over every frame is a quadratic form: Born's rule as Gleason's on $E_8$'s lines. Lean CRY-096 (part);
  computed ONE-111. `quantum.test_born::test_the_tick_keeps_only_the_sum_of_squares`,
  `quantum.test_born::test_every_frame_reading_is_a_quadratic_form`, `quantum.test_born::test_certainty_needs_the_observers_continuum`,
  `laws.test_laws::test_CRY_096_borns_rule_gleason_on_120_lines`.
- Squares of amplitudes leave no third-order term (Sorkin); superposition and the double slit on the net. Lean CRY-161,
  CRY-169. `laws.test_laws::test_CRY_161_sorkins_three_slit_test`, `laws.test_laws::test_CRY_169_superposition_and_double_slit`.
- Bell: on the pair the correlation is $\cos 2(a - b)$ and the CHSH value reaches $2\sqrt2$, never above (Tsirelson);
  Bell's local bound 2 is violated. Lean CRY-097, CRY-100, CRY-740. `laws.test_laws::test_CRY_097_bells_value_two_sqrt_two`,
  `laws.test_laws::test_CRY_100_bells_inequality_rebit`, `laws.test_established::test_H_010_bell_chsh_local_bound_and_two_sqrt_two`,
  `laws.test_established::test_H_011_tsirelson_bound`, `laws.test_established::test_H_079_bell_violation_by_the_pair`.
- No signalling, no cloning, unitarity. Lean CRY-098, CRY-102, CRY-064. `laws.test_laws::test_CRY_098_no_signalling`,
  `laws.test_laws::test_CRY_102_no_cloning`, `laws.test_laws::test_CRY_064_unitarity`.
- Dirac: the walk's turns generate $Cl(1,3)$; a full turn is $-1$, spin one half. Lean CRY-088, CRY-171.
  `laws.test_laws::test_CRY_088_dirac`, `laws.test_laws::test_CRY_171_spin_half_double_cover`.
- Schrödinger's free equation is the walk's slow limit, with explicit bounds; Klein–Gordon's shell. Lean CRY-090,
  CRY-089. `laws.test_laws::test_CRY_090_schroedinger_on_the_walk`, `laws.test_laws::test_CRY_089_klein_gordon_mass_shell`.
- Noether on the tick. Lean CRY-093. `laws.test_laws::test_CRY_093_noether_on_the_tick`.
- Hydrogen's levels: Dirac's Coulomb levels are the electron's mass read through the modem's lens at Bohr's speed;
  every hydrogen-like level NIST gives is the lens plus the Lamb shift (the coupling $\alpha$ put in). Computed in digits
  ONE-258. `atoms.test_binding::test_hydrogen_levels_are_the_electron_through_the_lens_at_bohr_speed`,
  `atoms.test_binding::test_every_hydrogen_like_level_is_the_lens_plus_the_lamb_shift`.
- The net's own kernel binds a light walker with levels $1, \tfrac14, \tfrac19$ and $n^2$ states (coupling put in).
  Computed in digits CRY-2071. `light.test_kernel::test_hydrogen_levels_and_lines_from_light_kernel`.
- With two chiralities the walk's 1s is the no-pair Dirac 1s. Computed ONE-342.
  `quantum.test_spin::test_dirac_and_brown_ravenhall_reference`, `quantum.test_spin::test_the_1s_alone_in_its_mirror_sector_is_the_full_solves_1s`.
- Gravity entangles two bodies: for two bodies each with two possibilities of place, the walk's phase is Newton's phase
  (target hit, Bose et al. 2017). Computed ONE-398; the rule that each possibility carries its own counts is a
  Setting (`turn_inside_each_possibility`). `quantum.test_gravity_entangles::test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase`,
  `quantum.test_gravity_entangles::test_14_the_rule_lives_in_config`.

Count: 11 claims.

**Key equations:**

$$p(\psi \to \phi) = |\langle\phi|\psi\rangle|^2, \qquad \sum_{\text{frame}} r^T M r = 1 \ \Rightarrow\ \text{a quadratic form}$$

$$E(a, b) = \cos 2(a-b), \qquad |\mathrm{CHSH}| \le 2\sqrt2 \ \text{(reached)}, \qquad \text{local bound } 2$$

$$\sin^2\Omega = \sin^2 m + \cos^2 m\,\frac{1 - \cos k_x\cos k_y\cos k_z}{2} \to \Omega^2 = m^2 + \tfrac14|k|^2, \qquad i\,\partial_t\Psi = -\frac{\Delta\Psi}{2M} + V\Psi$$

**Depth by level:**

- Note: one paragraph: squares survive the tick, so readings are squares (Born); the pair reaches Tsirelson's bound;
  the walk is Dirac's and its slow limit Schrödinger's; hydrogen's levels are the electron's mass through the lens.
- Letter: Born on $E_8$'s frames, the correlation and CHSH, the walk's shell and $Cl(1,3)$, Schrödinger's limit, the
  hydrogen levels at the lens; what is put in for each (the observer's continuum, the one $i$, the coupling).
- Article: Gleason on 120 lines and the certainty gap, the chain from the event of two to the correlation, the walk's
  limits with their bounds, the levels against NIST.
- Book: all of it, with the old map's Lean (CRY-096, 097, 098, 100, 102, 064, 161, 169, 088, 089, 090, 171, 093, 740),
  Kochen–Specker on $E_8$'s lines, exchange and Pauli, the many-electron atom.

**Old text to reuse:**

- Current: `book/quantum-mechanics-the-walk/two-walks.tex`, `quantum-equations.tex` (Born by the event of two;
  rewrite to lead with the frames of ONE-111), `kochen-specker.tex`, `bell.tex`, `rule-at-a-place.tex`;
  `book/atomic-and-nuclear-physics/first-atom.tex`; `book/matter-on-the-four-links/mass-shell.tex`.
- Stale: `book/atomic-and-nuclear-physics/first-atom.tex` lacks the levels at the lens (ONE-258, 14 Dec) and the
  two-chirality 1s (ONE-342, 14 Dec). Gravity entangling two bodies (ONE-398, 15 Dec) is in no book section.
  `bell.tex` states the real-against-complex value $6\sqrt2$, which has no test (below): keep it marked computed with
  its record, out of the note and the letter.

**Notes for the book:** "The cube of physics": the quantum corner $\hbar$ and the empty corner $G\,\hbar$, now partly
reached by the two-body phase.

**Not yet tied:** none of the abstract's sentences here: $-\,a\cdot b$ is ONE-414 (`quantum.singlet`), Fock's
sphere ONE-415 (`light.fock`), both tested since 15 Dec.

---

## 6. Atoms, nuclei and water

Hydrogen's levels on Fock's sphere and the walk's shells, the nuclei in units of helium-4, and the first molecules. Until 24 Dec
these claims stood under Quantum, where the list above still keeps them.

## 7. What is put in and what is not reached

The ledger of put-ins, the expected failures grouped, and how to check every claim.

**Claims:**

- Every put-in number lives in `physics/config.py` as a Setting with its kind, and every put-in or given number
  carries a price (whole, rational, algebraic, modem, measured, switch). Computed (a scan of the package).
  `test_config::test_put_ins_and_constants_live_in_config`, `test_config::test_every_put_in_has_its_price`,
  `test_config::test_config_ledger_kinds_and_cli`.
- Every module that uses a textbook law lists it as borrowed until a test shows it found.
  `test_config::test_every_module_using_borrowed_law_lists_it`.
- No measured number is typed: measured values come only from the data modules (CODATA, PDG, NIST, IAEA, Planck).
  `test_config::test_put_ins_and_constants_live_in_config`, `test_codata` (module).
- Every target the package does not reach is a failing test that states the target, never a pass that asserts the miss.
  `test_targets::test_no_target_miss_is_written_as_a_pass`, `test_targets::test_the_guard_sees_a_miss_written_as_a_pass`.
- Every comparison with the PDG is one list, each prediction the package's function, each status following its pull.
  Computed in digits ONE-365. `particles.test_pdg_views::test_every_row_holds_its_tolerance_or_is_off_on_purpose`,
  `particles.test_pdg_views::test_each_prediction_is_the_package_functions_output`.

Count: 5 claims.

**The ledger** (`python -m physics.config --ledger`; 15 Dec): 86 Settings: 42 put in, 17 interpretation, 11 borrowed,
6 found, 6 numerics, 4 given. The put-ins, grouped for the text:

- The walk and the atom: `mass_angle` ($\pi/4$, a turn/8), `a_B` (4), `g` ($\pi/4$), `fk_alpha` (1/4),
  `electric_coupling` ($\pi/4$), `net_potential`, `coulomb_attraction`, `shell_drop` (1/2), `jaynes_1s_target`.
- Measured, taken as given: `alpha_em` (CODATA; the holon's $1/128$ beside it), `mass_ratio_mp_me` (CODATA),
  `helium4_binding`, `deuteron_binding` (IAEA).
- The couplings as counts of the day: `weak_per_day` ($\alpha_W = 1/30$), `strong_per_day` ($\alpha_s = 3/30$),
  `gravity_halvings` ($\alpha_G = \alpha\,2^{-120}$), `universe_combinations` ($N\alpha_G^2 = 1920$).
- The modem's switches: `link_order`, `modem_placement`, `world_meeting`, `lens_plane`, `place_order`,
  `observer_directions_continuous`, `walk_turn_in_clock`, `reflection_order`.
- The nuclear chart: `chart_pair`, `chart_count` (fitted), `chart_push`, `chart_layer`, `chart_inner`,
  `chart_inner_range`, `chart_odd`, `chart_left_out`, `chart_closures`, `chart_bit_positions`, `nucleon_spin_split`.
- Windows of the screen: `phase_window_radius_sq`, `cut_and_project_window`, `cut_and_project_radius`,
  `boltzmann_day_period`.

The text says the ledger in one sentence a level (abstract point 4: Coulomb and $\alpha$ in atoms, the nuclear well,
which link order) and prints it in full in the sheets (below).

**The expected failures** (66 on 15 Dec, in the nine groups of test_paper.LETTER_GROUPS, counted by the package; each `@expected_failure(reason)` stating its target):

- A. The quark and family masses (21): `particles.test_colour_table::test_T1_the_down_quark_ratios`,
  `::test_T2_the_up_quark_ratios`, `::test_T3_the_quarks_koide_q`; `particles.test_koide_table::test_T4_the_order_with_the_states_on_the_families`,
  `::test_T5_the_down_quarks`, `::test_T6_the_up_quarks`; `particles.test_family_ladder::test_up_quarks_split_by_family`,
  `::test_three_family_masses_from_the_package`, `::test_family_mass_ratios_from_the_package`;
  `modem.test_families_from_the_side::test_the_family_mass_ratios_come_from_the_package`;
  `modem.test_family_wheel::test_target_equal_colours_on_every_reading`, `::test_target_up_type_mass_ratios_from_the_wheel`,
  `::test_target_down_type_mass_ratios_from_the_wheel`; `modem.test_rolling_triangle::test_target_three_family_masses_from_the_rolling`,
  `::test_target_the_order_e_mu_tau`, `::test_target_koide_from_the_rolling`, `::test_target_brannen_phase_from_the_rolling`,
  `::test_target_lepton_mass_ratios`, `::test_target_up_quarks_split_by_family`;
  `particles.test_quark_angle::test_the_quark_angles_come_from_the_ladder`, `::test_the_quark_radii_come_from_the_ladder`.
  (The leptons are reached by the events table, section 5; the rolling and the wheel are other routes that do not.)
- B. The mixing angles (3): `modem.test_angular_momentum::test_the_cabibbo_angle_comes_from_the_package`;
  `particles.test_pmns_guesses::test_theta13_from_the_measured_cabibbo_angle`, `::test_theta13_from_a_rational_or_a_clock_of_the_counts`.
- C. The couplings (1): `machine.test_two_ticks::test_the_clocks_order_the_couplings_meetings`.
- D. Gravity beyond the vacuum and the horizon's spectrum (4): `spacetime.test_jacobson::test_the_area_coefficient_is_one_for_every_local_horizon`
  (the net's links per area depend on the normal), `::test_uniform_ball_obeys_the_equation_of_state`,
  `::test_two_bodies_at_rest_obey_the_equation_of_state`; `spacetime.test_evaporation::test_page_1976_rates_with_greybody_factors_and_species`.
- E. The nuclei (6): `nuclei.test_force::test_the_swap_gives_the_light_nuclei_bindings`;
  `nuclei.test_deformation::test_c_gives_the_light_nuclides_with_a_kind_at_six_their_two_plus`,
  `::test_c_gives_the_nuclides_beside_a_closure_their_two_plus`, `::test_c_gives_the_actinides_their_two_plus`,
  `::test_c_gives_the_doubly_closed_and_the_lightest_their_two_plus`, `::test_c_gives_zirconium_96_and_98_their_two_plus`.
- F. The atoms (1): `atoms.test_valence::test_every_ground_multiplicity_comes_from_the_package`.
- G. (gone, 15 Dec: the abstract's guard passes since the singlet and Fock's sphere were tied.)
- H. The strong force and collisions (8, added 15 Dec, run 2715): `collision.test_collision_labels::test_the_r_ratio_below_charm_is_the_pdgs`,
  `::test_the_r_ratio_above_bottom_is_the_pdgs`; `collision.test_collision_targets` (charmonium, bottomonium, string tension,
  lightest wake, charged multiplicity, GLS values). (`collision.test_plate_guards::test_target_every_fusion_on_the_plate_wakes_whole`
  was the ninth until the plate was mended, 16 Dec.)
- I. Phases and the clock (4, added 15 Dec, run 2714): `e8.test_phase_reach` (PS (3.9) without and with its divisor factor,
  the counts' size, Brewer 2019's clock).
- H, continued (10 since 16 Dec, run 2717): `collision.test_collision_labels::test_the_package_alpha_s_at_the_z_is_the_pdgs`
  (alpha_s(M_Z) = 1/10 against the PDG's 0.1180 +- 0.0009), `::test_the_r_ratio_below_charm_with_the_pdgs_alpha_s_is_the_pdgs`
  (established QCD's own miss below charm, +1.4); the R windows now use the series to a^3.
- Compact stars (9 since 16 Dec, run 2716): `nuclei.test_star` (five) and `nuclei.test_crust` (BPS's sequence, the sequence
  from measured masses, the measured part's takeovers, APR's proton fraction).
- Mirrors and the arrow of time (5, added 16 Dec, run 2718): `machine.test_cpt` (running back is CP run forward;
  a reversal that negates every charge; every meeting run back; the half turn on both pairs; T broken as much as CP).
- Mirrors and the arrow of time (18 since 16 Dec, runs 2719-2721): `machine.test_arrow` (CPT for fusion, for passing; CP broken),
  `machine.test_cpt_sweep` (CPT of annihilation, fusion, the places' merge and radiation, the holons' passing; radiation's
  headings independent of the order of adding), `machine.test_one_arrow` (the counts symmetric about the start, a failed
  prediction; Boltzmann's approach; the wall's count an area; Sakharov's eta_B).
- Time translation, state and hidden choices (6, added 16 Dec, runs 2722, 2723): `machine.test_stateless` (the day as the
  clock; fusion, the full hop and the world from their chronons; Noether's energy under every rule),
  `machine.test_hidden_choices` (the orbits' numbering).
- Established targets written in one pass (46, added 16 Dec), by module into groups: `established.test_est_generations` to
  the mixing, `est_particles` to the strong force and collisions, `est_gravitation` to gravity beyond the vacuum,
  `est_atomic_nuclear` to the nuclei; new groups: the gauge fields (`est_gauge`), quantum mechanics on the walk
  (`est_quantum`), electromagnetism and light (`est_electromagnetism`), Lorentz invariance and its theorems
  (`est_spacetime`, `est_matter`), thermodynamics (`est_thermodynamics`), the expanding universe (`est_cosmology`).
- Meetings: annihilation, pair creation and binding (6, a new group, added 16 Dec, run 2724): `machine.test_meetings`
  (every e e+ pair to two lights, out of reach by counting; each light one electron's energy, 30 against 6; a bound pair
  split by a light; exactly one meeting for all three; room in the thirty bits; lights of more than one energy).
  Breit and Wheeler reached for one electron root (a passing target). Book: reversing-the-turn, paragraph Meetings from
  the holon; pointer in interactions; negative-results group and failed predictions. Article and letter: section 1
  (running back) and section 6; appendix B.
  (The counts above are of their day; the letter's section 6 and test_paper.LETTER_GROUPS hold the current ones.)

The abstract names A (the quark masses), B (Cabibbo's angle) and E (the light nuclei) as not yet reached.

**How to check:** the Lean proofs (`lake build`; the records with a Lean theorem name it); the tests
(`python -m physics.tests.run_all`, one line per test, `ok`, `xfail` with its reason, or `FAIL`); the registry and its
map; the repository, public, with the settings file, the data modules and the sheets.

**Key equations:** none; the ledger and the list are tables (the sheets).

**Depth by level:**

- Note: one paragraph: what is put in is counted once; the misses are published with the hits; where to check.
- Letter: the standard model input by input (the letter's table, updated); the ledger by group in one paragraph; the
  expected failures by group.
- Article: the ledger with each put-in's price and what rests on it; each expected failure with its reason.
- Book: everything, with the old map's premises and the negative results.

**Old text to reuse:**

- Current in part: `book/what-is-put-in/standard-model-inputs.tex`; `book/relatives-in-print/relatives-in-print.tex`.
- Stale: `book/what-is-put-in/put-ins.tex` (11 Dec): it describes the old ledger and atlas, not the settings file;
  `book/negative-results/negative-results.tex` (13 Dec): written before the expected failures (15 Dec); rewrite as the
  groups above plus the routes the negative results already hold. `book/what-is-put-in/crystal-kept.tex` (11 Dec):
  about the old crystal, for the book only.

**Notes for the book:** abstract point 4 (name the put-ins in one sentence) and point 5 (every number tested against
NIST, CODATA, IAEA and PDG, misses published with the hits); "The work is also a paper machine" (a result earns its own
paper when it fills a named law, an established result or a constant).

**Not yet tied:** none.

---

## The sheets (appendix)

Each level ends, after the references, with "The sheets": condensed cheat sheets generated from `physics.observer.sheets.cheatsheet`
and the package into `paper/sheets/*.tex` by one script, never typed, with a test that they are current. A cell is
(LaTeX, source); the sheet holds no physics. Grey is open, white with a dash cannot be (its test says why). The note
and the letter carry the condensed sheets, the article and the book the full ones; the note keeps its star table in the
text and has no sheets of its own (it points to the letter's), so the table is not printed twice. Built by
`tools/paper_sheets.py` into `paper/sheets/`, checked by `tests/test_paper_sheets.py`.

**Sheet 1. The E series and the big sheet, condensed: subjects by storeys.**

- Rows: the concept groups of `cheatsheet.BIG_GROUPS`: the alphabet (`ALPHABET`), the shares (`SHARES`), the laws with
  the ticks (`TICK_LAWS`), the concepts (`ROW_GROUPS`: light; where and when; how much; what couples; counting ways),
  the constants (`CONSTANT_GROUPS`), the numbers where each is built (`NUMBERS`).
- Columns: `cheatsheet.BIG_COLUMNS`: $E_0 \dots E_{16}$ with the layers inside their storey ($E_8$: one holon, holons;
  $E_9$: waves, projection; $E_{12}$: screen, lens), then the four views. Condensed: $E_0$, $E_1$–$E_7$ merged (first
  birth only), $E_8$, $E_9$, $E_{12}$, the views; the series rows from `SERIES` (det, inertia, roots, clocks) as a header.
- Filled by: `cheatsheet.big_cell`, `render_big`, `SERIES` (tests `e8.test_series_overview::*`, `test_storeys_below::*`).
- Levels: note and letter the condensed form (one page); article and book the full `render_big` page.

**Sheet 2. The four columns: holon | modem | Einstein | Newton.**

- Rows: energy, momentum, mass, velocity, inertia (and in full: light, time, distance, charge, temperature).
- Columns: `holon`, `projection` (the modem, $E_9$), `einstein`, `newton` of `cheatsheet.ROWS`; in full also `waves`,
  `screen`, `lens`, `quantum`, `statistical`. The arrows: holon to modem modulation, modem to Einstein the projection
  (exact, both ways), Einstein to Newton the slow limit (a series in $v$, one way).
- Filled by: `cheatsheet.ROWS[...]` cells; tests `modem.test_seesaw::test_the_seesaw_is_the_particles_quantum_numbers`,
  `::test_energy_momentum_and_mass_in_one_place_the_modems_projection`, `::test_a_boost_rocks_the_seesaw_and_keeps_the_mass`,
  `::test_inertia_a_push_changes_the_lighter_ones_velocity_more`, `modem.test_views::test_einstein_from_the_two_sides`,
  `::test_newton_is_the_slow_limit`, `modem.test_recoil::test_two_lights_back_to_back_weigh_four_e1_e2`.
- Levels: the note's star table (five rows, four columns) in the text; the letter the same in the appendix; article
  and book the full concept sheet (`cheatsheet.render` page 3; page 1 is the E series, page 2 the cube).

**Sheet 3. Computed against measured.**

- Rows: every comparison: PDG (`particles.pdg_views`, `sheets/pdg.json`), NIST (`sheets/nist.json`), IAEA
  (the nuclear chart's summary), CODATA (the constants of `cheatsheet.CONSTANTS`).
- Columns: quantity, law, predicted (the package's function), measured (with its error, from the data module), pull or
  relative miss, status (within error, within 1%, limit, off on purpose), test.
- Filled by: `particles.pdg_views` rows; `test_site_status::*`; `particles.test_pdg_views::*`.
- Levels: note and letter the headline rows (leptons, $\tau$ from Koide, hydrogen's levels, the light nuclei,
  $1/\alpha$ at the scale named); article and book all rows.

**Sheet 4. The ledger of put-ins.**

- Rows: every Setting of `physics.config.DEFAULTS`, grouped by kind (put in; interpretation; borrowed; found; given;
  numerics) and within put in by the groups of section 6.
- Columns: name, value as printed, price (`config.PRICES`: whole, rational, algebraic, modem, measured, switch),
  meaning (one line), used by, for borrowed: what would find it.
- Filled by: `physics.config` (`--ledger`); `test_config::*`.
- Levels: note and letter the counts by kind and the put-ins with their price; article and book every Setting.

**Sheet 5. The expected failures.**

- Rows: every test marked `expected_failure`, grouped A to G as in section 6.
- Columns: target (the test's docstring, first line), the reason (the mark), the record of the run that tried, what
  size of computation it needs where that is the limit.
- Filled by: an AST scan of `physics.tests` for the mark (as `test_targets` and `test_abstract` read it).
- Levels: note and letter the groups with their counts and one target each; article and book every row.

**Sheet 6. The day's $2 \times 3 \times 5$ block.**

- Rows and columns: the thirty ticks of a day laid out by their residues, $t \bmod 2$ against $t \bmod 3$ (six cells)
  in five panels $t \bmod 5$; in each cell the bit $g_t$ of a chosen root, and beside the block the root's steady part
  $f/30$ and its three carriers $P_2 a$, $P_3 a$, $P_5 a$. One block for the right-handed electron, one for a quark
  doublet, one for the W.
- Filled by: `modem.readout.bits`, `physics.modem.modulation` (the carrier projectors), `modem.durations`; Lean CRY-1854;
  tests `machine.test_two_coxeter_elements::test_e_both_split_by_the_chinese_remainder_theorem`,
  `modem.test_modem::test_brightness_adds_to_two_and_steady_is_day_sum`.
- Levels: note and letter one block (the electron); article and book three, with the table of seven classes.
