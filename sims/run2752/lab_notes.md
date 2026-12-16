# Run 2752: the ring's scale, a vacuum without lepton number, one doublet, the Goldstones

Test-driven physics: the targets are the chapter, src/python/physics/tests/machine/test_ring_scale.py (each with its
source), written first and seen red; then the physics in the package (physics/machine/condensate.py, structure only:
it names nothing). Record CRY-NEW-547. Follows run 2744 (CRY-NEW-539).

## Searched first

The coordinator's search (both registries; `condensate ring scale`, `Z prime unification lepton vacuum`): CRY-NEW-539
(run 2744, the tick's orbit vacuum, rho = 1 exactly, the ring at the weak scale, rho - 1 -> 4/(5 lambda) with the
ring's own orbit), CRY-NEW-538 (run 2742, light as the unseen Cartan direction; the meeting of alpha_s and alpha_em
at 6.8e14 GeV from the PDG's couplings), CRY-NEW-360 (the three couplings run from the hinge do not meet),
CRY-NEW-160/159 (the modem's screening of alpha_em). Mine (this repository's registry, `Higgs doublet orbit lepton`,
`unification scale stretch level`; seen.py `Goldstone eaten broken generators`): CRY-NEW-47 (runs 2317, 2318: the
ring's roots standing at a weight G give the neutral sector a type I seesaw, light states falling as 1/G: the ring
condensate as a Majorana mass), CRY-1664, CRY-1694 (Lean: the 40 doublet-shaped roots sit four on each of the ten
pairs of places; exactly ten neutral L-type, two a pair with their opposites), CRY-1681 (each doublet root sits on two
of five places). seen.py: nothing on Goldstones or eaten generators. In the package: machine/condensate.py (2742,
2744), modem/unification.py (meeting(i, j): the hinge's couplings meet pairwise at t = 432/109, 488/111, 120/23 turns,
M/M_Z = e^(2 pi t) = 6.5e10, 9.9e11, 1.7e14, read before the predictions), e8/series.py (stretch_exact(n) =
1.176, 1.230, 1.261, 1.281 for n = 10..13, the limit 1.3247; coxeter_order(9) = None: affine, no finite order),
stack/frame.py; dictionary.higgs_roots (the Lbar roots on the six pairs without k0), lepton_doublet_roots (the four
pairs with k0), lepton_number = B - (B - L), B - L = (4Y - X)/5.

New relative to CRY-NEW-539: a scale for the ring tested candidate by candidate; the lepton number of every vacuum
the tick keeps counted exactly and tied to B - L; the five roots read as one doublet; SU(5)' gauged whole (its 20
roots, not only its Cartan), with the Goldstones counted.

## What is tested, and predictions (written before any code)

Units of the module: one coupling, the weak vacuum |Phi_w|^2 = v^2 = 1 gives m_Z^2 = 4/5; the ring's orbit at total
weight u^2 gives the ring's four Cartan directions m^2 = u^2 (3 - phi)/5, u^2 (2 + phi)/5 (twice each, CRY-NEW-539).
The PDG's floor (S056, the weakest, Z_eta > 3.9 TeV) is (3900/91.19)^2 = 1829 m_Z^2, so the ring needs
    (u/v)^2 (3 - phi)/4 > 1829,   u/v > 72.8.
With one Higgs root (one doublet) and the ring's orbit, rho - 1 -> 4/(5 lambda) with lambda = u^2/5 per ring root
(2744), i.e. rho - 1 = 4 v^2/u^2 to leading order; the PDG's rho_0 = 1.00031(19) wants it below 0.00069 (2 sigma).

(1) The scale, candidate by candidate, as u/v and as u^2/v^2 where both are readings:
    the day (30), the frame (120), frame/day (4), the hinge (64/15), the stretches lambda_10 .. lambda_13 and their
    limit, phi per level of the stack, the ratio of the Coxeter orders of E9 and E8 (E9's is infinite), the three
    meetings of the hinge's couplings (e^(2 pi t)).
    Predict: u/v = 120 (the frame) is the only count that clears the floor: (u/v)^2 (3 - phi)/4 = 4975,
    m/m_Z = 70.5 (6.4 TeV, above all four limits, the largest 5.15 TeV), and with one Higgs root
    rho - 1 = 4/14400 = 1/3600 = 2.8e-4 (PDG 3.1(1.9)e-4: 0.2 sigma). u/v = 30, 4, 64/15, the stretches, and
    u^2/v^2 = 120 all fall below (red). phi per level clears it from phi^9 on: the level is not forced (red). E9's
    Coxeter order is infinite: no number (red). The meetings clear the floor by ten orders and give rho - 1 ~ 1e-22
    (green as a floor), but identifying the ring's mass with a meeting is a reading, and the meetings differ by 10^4.
    The target "the structure forces one scale" stays RED: the frame and the meetings both pass, and u/v against
    u^2/v^2 is not read.
(2) A vacuum without lepton number. Predict: of the 20 neutral colourless doublet-shaped roots (12 Higgs-shaped on the
    six pairs without k0 and their opposites, 8 lepton-shaped on the four pairs with k0), the w^6 orbits are four of
    five; a 5-cycle of places carries a pair through each place twice, so every orbit holds exactly two pairs with k0:
    0 L-free orbits (exact). No non-negative weights on the 12 Higgs-shaped roots make the Z-ring block vanish (the
    block of v and of -v is the same, p r^T; the six r lie on one side). And the theorem behind it: a vacuum of roots
    with B = 0 and L = 0 has B - L = 0 on every root, so the Cartan direction of B - L is unseen: a massless neutral
    boson beside the photon and the gluons whenever the whole Cartan is gauge. So "L kept" and "the ring heavy"
    exclude each other: RED, exactly, for every vacuum. The ring's own roots: the 8 touching k0 carry L = +-1, the
    12 of SU(4) L = 0; every w-orbit of ring roots holds two of the 8.
(3) One doublet. Predict GREEN: w^6 fixes every root of the Standard Model's gauge algebra (it is the identity on
    periods 1, 2, 3), so the five roots are one doublet carried to five pairs of places by a symmetry that commutes
    with the gauge group; the orbit's vacuum Phi = sum_k E_(v_k) is the neutral member of one SU(2) doublet:
    [E_W+, Phi] != 0, [E_W+, [E_W+, Phi]] = 0, [E_W-, Phi] = 0 for the right sign, one hypercharge (the Higgs basis).
    The PDG's one H as a field count (the other four combinations heavy) stays RED: no potential is read.
(4) The Goldstones with SU(5)' gauged (the ring's 20 roots and its 4 Cartan directions). Predict GREEN: the number of
    massive ring gauge fields equals the number of broken ring generators (rank of the mass matrix = 24 - dim of
    the stabilizer): no Goldstone is left. NEW, predicted RED: the ring's orbit with equal weights is a cyclic
    (Coxeter) element of SU(5)' (Kostant 1959): it commutes with the four compact circulants, so four ring gauge
    bosons stay massless at any u; the Higgs orbit, as a sum over the five places' pairs, is also neutral under
    them, so the tick's whole vacuum leaves 8 + 1 + 4 = 13 massless gauge fields: RED against the Z' floor.
    With a single Higgs root they get masses at the weak scale (red too).

## Results (computed, exact unless said; tests/machine/test_ring_scale.py: red first 18 FAIL, 3 xfail, 0 ok on the
## first 21 (red.txt); now 26 tests, 12 ok, 14 expected failures (green.txt), about 3 minutes on a loaded machine)

The package: physics/machine/condensate.py (names nothing) gains with_ring, lightest_ring_mass, orbits, plane_part,
rank_of, fixes, raised, broken_count, massive_count and ring_mixing:

    rho = 1 + q v^2/u^2 + O(u^-4),   q = b^T R^-1 b  (exact),   R_ij = (1/5) sum_s <h_i, s><h_j, s>,  b_i = <h_i, v>,

the Schur complement of the ring's block (Sherman and Morrison): with one Higgs root v at weight 1 and the ring's orbit
at total weight u^2 the Z falls to |p|^2/(1 + q/u^2). Found: q = 4 or 2, by how the Higgs root's pair of places lies
against the ring's orbit (adjacent or not); 2744's 4/(5 lambda) is q = 4 with u^2 = 5 lambda. Checked against the
eigenvalues at u/v = 120 to O(u^-4) (green).

(1) The scale. The ring's four Cartan masses at u: m^2 = u^2 (3 - phi)/5, u^2 (2 + phi)/5 (twice each); the floor
    (S056, Z_eta > 3.9 TeV = 42.8 m_Z) needs u/v > 72.8. Candidate by candidate (prediction held on every one):
      u/v = YEAR = 120 (the frame, one level up the stack):  m/m_Z = 70.5 and 114 (6.4 and 10.4 TeV), above all four
            limits (the strongest 5.15 TeV): GREEN;  rho = 1 + 4/14400 = 1 + 1/3600 = 1.000278 (q = 4; 1.000139 for
            q = 2) against the PDG's 1.00031(19): 0.2 sigma (0.9 sigma): GREEN.
      u/v = DAY = 30: 17.6 m_Z (1.6 TeV), RED.  u/v = YEAR/DAY = 4: 2.35 m_Z, RED.  u^2/v^2 = YEAR: 6.44 m_Z and
            rho - 1 = 0.034, RED.  the hinge 64/15 (or its root): 1.21 m_Z, RED.  the stretches lambda_10..13 and the
            plastic limit: at most 0.78 m_Z, RED.  phi per level: clears from phi^10 = 123 on, no level read, RED.
            E9/E8 Coxeter orders: E9's is infinite, no number, RED.
      the meetings of the hinge's couplings, m/m_Z = e^(2 pi t), t = 432/109, 488/111, 120/23: 6.5e10, 9.9e11, 1.7e14
            m_Z, rho - 1 ~ 1e-21: GREEN as a floor, but the identification of the ring's mass with a meeting is a
            reading, and the three differ by 10^4.
    "The structure forces one scale": RED (prediction held): the frame and the meetings pass, and the frame passes as
    u/v but not as u^2/v^2. A guide, not a result: u/v = 120 with one doublet is the only count that clears the floor,
    and it lands rho_0 at 0.2 sigma.
    With the tick's orbit vacuum (2744) rho = 1 at every u; with one Higgs root, rho - 1 = q v^2/u^2 > 0, the PDG's
    sign, and at the frame its size.
(2) Lepton number. Prediction held, exactly. The 20 neutral colourless doublet roots are four w^6 orbits of five,
    each with 2 lepton-shaped roots (a 5-cycle carries a pair through each place twice, so every orbit meets k0 twice):
    0 L-free orbits, RED. No weights >= 0 on the twelve Higgs-shaped roots (both signs) cancel the Z-ring block
    (p_v r_v^T is the same for v and -v; the six ring parts lie on one side of their mean), RED. The theorem under both
    (GREEN as a fact): the Cartan direction of B - L has <h, v> = B - L = 0 on every root with B = L = 0, and is
    independent of the photon and the two neutral gluons (rank 4); so a vacuum keeping B and L leaves a massless B - L
    boson whenever the whole Cartan is gauge: the vacuum of every L = 0 doublet and ring root leaves 4 massless Cartan
    directions, RED. "L kept" and "the ring heavy" exclude each other for every vacuum, not only the tick's. The ring's
    own 20 roots: the 8 joining k0 to a family place carry L = +-1, the 12 of SU(4) none; each w-orbit on the ring holds
    one of each sign (GREEN, as predicted). The textbook's counterpart is gauged B - L broken by a field with L != 0
    (Marshak and Mohapatra 1980), which is how CRY-NEW-47's seesaw reads the ring.
(3) One doublet. GREEN, as predicted: w^6 fixes every root of the Standard Model's gauge algebra (it commutes with the
    gauge group); the five roots share one plane part, sit on five pairs of places, each place twice; the orbit's
    vacuum Phi = sum_k E_(v_k) is lowered to zero by one W root and raised by the other to a charged state of charge
    Q(v) + Q(W) that it raises no further: one doublet's neutral member (the Higgs basis). The PDG's one H as a field
    count (the other four combinations heavy) stays red in 2744's test: no potential is read.
(4) Goldstones, SU(5)' gauged whole (its 20 roots and its four Cartan directions beside the Standard Model's twelve).
    GREEN: massive fields = broken generators (rank of T -> [T, Phi]) for the tick's vacuum and for one Higgs root,
    each with the ring at u/v = 120: no Goldstone left. GREEN, as predicted (Kostant 1959): the ring's orbit alone,
    equal weights, is a cyclic element of SU(5)': 12 + 4 massless, four ring directions unbroken. And for every vacuum
    the tick keeps on the ring (weights 0, 1, 2 on each of its four orbits, 80 vacua): exactly 4 unbroken, RED against a
    ring broken whole. FAILED prediction: I said the tick's Higgs orbit is neutral under those four and 13 fields stay
    massless; it is not: with the Higgs orbit 9 stay massless (eight gluons, the photon), the test "no extra massless
    boson" is GREEN. But the four take their masses from the weak vacuum alone, whatever u:
        the tick's vacuum: m^2/m_Z^2 = 0.118, 0.136, 0.346, 0.840;   one Higgs root: 1/4, 1/4, 1/2, 1/2
    (m^2 = 1/5, 1/5, 2/5, 2/5 against m_Z^2 = 4/5): RED against the Z' floor. And with the tick's vacuum the Z mixes
    with them: rho = 0.976 (RED); with one Higgs root the Z mixes with nothing new, rho = 1 + 4/YEAR^2 (GREEN).

Which way the tests point: one doublet (a single Higgs root, L = 0) with the ring's own orbit one frame up,
u/v = 120, reaches the floor and rho_0 (0.2 sigma) as long as only the ring's Cartan is gauge (2744's setting). Gauged
whole, SU(5)' keeps four directions that any ring vacuum the tick keeps cannot break: they stay at the weak scale. So
either the ring's roots are not gauge fields of the plane's world, or the ring's vacuum is not one the tick keeps.

## Slips

- The first green run found test_the_structure_forces_one_scale passing: the eigenvalue rho at u^2 ~ 1e22 lost all
  precision, so the meetings failed _passes for a numerical reason. Fixed before any record by ring_mixing (exact q,
  the Schur complement): _passes now takes rho = 1 + q/u^2; the test is an expected failure again for its stated reason.
  The Schur test was written after ring_mixing (its red not seen); its first tolerance 10/u^4 was below the O(u^-4)
  term (16/u^4) and was widened to 100/u^4.
- test_the_ring_gauged_whole_leaves_no_extra_massless_boson was written as an expected failure (prediction 13) and was
  reached: its mark is removed (green). Five tests were added after the first red run, their red not seen before the
  numbers: the Schur test, the ring's orbit alone (Kostant, predicted before), the floor with SU(5)' whole (it replaced
  the one-Higgs floor test written first, red, with the same target), rho with SU(5)' whole for one root (green) and for
  the tick's orbit (mark), the tick-kept ring vacua (mark).
- _extra_light first counted the ring's own heavy fields (below u^2/2) as light; fixed to the weak scale (below 10).
- The Coxeter test first raised a TypeError (None / 30), not caught by the mark; it now asserts the order exists.

## Limits

- Masses with one coupling and |Phi| = 1; the ring's own masses in digits where irrational (in phi by hand).
- No potential: why the vacuum is one root or an orbit, and u, are not read; the frame is a candidate, not forced.
- The Z' limits are model-dependent (SSM, chi, psi, eta couplings); the ring's bosons couple to the places (family
  numbers and X), whose own limits (flavour changing) are not tested here.
- Tests run: test_ring_scale, test_ring_heavy, test_condensate, test_sides, test_config, test_numbers, test_turn,
  test_targets, test_procedure (and what tools/commit.py's touched tests add).
