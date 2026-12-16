# Run 2744: the photon pure: what makes the ring's Cartan directions heavy (or not gauge at all)

Test-driven physics: the targets are the chapter, src/python/physics/tests/machine/test_ring_heavy.py (each with its
source), written first and seen red; then the physics in the package (physics/machine/condensate.py, structure only:
it names nothing). Record CRY-NEW-539.

## Searched first

The coordinator's search (both registries; `condensate rho Higgs doublet`, `ring Cartan neutral boson`): CRY-NEW-538
(run 2742: light is the Cartan direction the condensate does not see; with the ring's four Cartan directions light,
rho = 2/5 and the electron's H_a leaves 6/5 (left), 4/5 (right) on the ring), CRY-NEW-532 (the dictionary's neutral
bosons), CRY-837 (rho = 1 among the constants that fall out), CRY-156 (the Higgs census, open), CRY-1240 (the arm ring
above E8). Mine, in the package: machine/condensate.py and its test (run 2742); dictionary.higgs_roots,
generation_places (reading A: the families on the ring's places, k0 set aside); spacetime/modem_links.py (run 1804:
the copies' carriers tau_j - tau_k are E12's steps n_a - n_b under one Weyl element); modem/durations.link_map (the
move on the four links; over a year rank 1, the day sum only); modem/momentum.py (E, p, m^2 on the links);
modem/places.py (the energy move sum g^2 = ... + 6 |P_5 a|^2 a day: C-even). The PDG: rho_0 = 1.00031(19) is not in
physics.data (the 2024 electroweak review, eq. 10.87a, is added as a row); the Z' limits are in the summaries (S056)
but read only as values, not as limits (a reader for '> 5150' is added to physics.data.pdg).

## What is tested, and predictions (written before any code)

Candidates, all tested (the coordinator's (a) to (d), the owner's (e) added mid-run):

(a) a second condensate on the ring's own roots. Predict: the roots lying in ker Phi_5(w) are 20 (an A4, SU(5)');
    they have no part on periods 1, 2, 3, so they leave the Standard Model's twelve generators massless and do not
    touch rho by themselves. One orbit of the tick spans the ring (all four directions heavy). With the Higgs root's
    ring part r != 0 the Z mixes with the ring: m_Z^2 drops by a Schur complement, rho = 1 + O(v^2/u^2) > 1 (the
    PDG: heavy Z' generally give rho_0 > 1). The scale u is not forced: the Z' target stays red.
(b) the ring's directions as the generations' (reading A). Predict: the ring's charges depend only on the places a
    root sits on: span(X, the family differences) (E8 > SU(5) x SU(5)', SU(5)' > SU(4)_family x U(1)_X). Not gauge,
    they are global charges; every colourless neutral doublet root has 6/5 of its |v|^2 = 2 on the ring, so the
    vacuum breaks them: Goldstone bosons. Red for "a vacuum the ring does not see".
(c) the condensate as an orbit sum. On the Cartan the mass matrix is sum_i |c_i|^2 v_i v_i^T (positive): the ring
    part cannot cancel in the masses, but the plane-ring MIXING is p (sum_i |c_i|^2 r_i)^T, so it cancels when the
    weighted ring parts sum to zero. w^6 (period 5 on the ring, identity on periods 1, 2, 3) maps a neutral Higgs root
    to five roots with one plane part and ring parts summing to zero (1 + w + ... + w^4 = 0 on ker Phi_5). Predict:
    with the whole Cartan, rho = 1 EXACTLY (green), photon massless coupling as Q, gluons massless; but the ring's
    four directions get masses of the electroweak scale (trace 6/5 against m_Z^2 = 4/5): Z' red. The orbit holds
    lepton-shaped roots (an L on a pair with k0), so the vacuum carries lepton number: red against L kept. And no
    condensate of the six Higgs-shaped roots alone has zero ring part (their X parts all agree): rho = 1 with a light
    ring needs lepton-shaped roots in the vacuum.
(d) the breaking chain. Predict: the ring's 20 roots and the 20 roots orthogonal to the ring are two A4's, and
    E8 > SU(5) x SU(5)' (Slansky 1981, Table 6.x: 248 = (24,1) + (1,24) + (10,5) + (10bar,5bar) + (5,10bar) +
    (5bar,10)): green. The ring is SO(10)'s X and the four families' SU(4) Cartan; the chain puts them above the
    weak scale, but no scale is read: red.
(e) the ring as the four links' (the owner's): (e1) the rank split 8 = 4 + 4 is periods 1, 2, 3 (W3, B, two neutral gluons)
    and the ring, whose eigenvalues zeta^k (k = 1..4) are one Galois orbit of order 4 = LINKS = YEAR/DAY: green.
    (e2) a map ring -> links that makes a root's ring part its 4-momentum: today's link_map over a year reads the day
    sum only (rank 1, the ring unseen): red; I expect some window to be injective on the ring but to see periods 2, 3
    as well. (e4) any LINEAR reading of the ring as (E, p) negates E under a -> -a (C, CP), while CPT keeps a
    particle's and its antiparticle's energy equal: red for a linear reading; the modem's energy move (sum g^2) is
    C-even and does give the ring a share 6 |P_5 a|^2. (e3) rho_0 = 1 with the gauge Cartan: green (as 2742); e+ e-
    without an extra neutral boson: red while (e2) is red.

Tests also: Q kept (green), C (E_-v) the same spectrum (green), one doublet (red).

Added after the first predictions, before any code: (d, e) the carriers tau_j - tau_k that run 1804 carries onto
E12's steps n_a - n_b lie in the ring (predicted: yes, if the ring is the families'); (e) the ring's form carries
the Minkowski form of a 4-momentum (predicted: no; the ring is inside E8, whose form is positive definite).

## Results (computed, exact unless said; tests/machine/test_ring_heavy.py: red first 15 FAIL, 5 xfail, 0 ok (red.txt);
## now 11 ok, 10 expected failures (green.txt), about 14 s)

The package: physics/machine/condensate.py (names nothing): ring_part, ring_roots, orbit, orbit_condensate,
ring_condensate, ring_sum, mixing, unseen_by, neutral_masses, mass_matrix_of, mass_spectrum_of, charged_mass,
ring_masses, clock_energy, galois_orbit. A vacuum of several roots is {v_i: |c_i|^2}; on the Cartan

    M_hk = sum_i |c_i|^2 <h, v_i><k, v_i>,     plane-ring block = p (sum_i |c_i|^2 r_i)^T   (one plane part p).

physics/data/pdg.py: limit(pdgid) reads a limit the summaries print only as text (S056: Z'_SSM > 5150, Z_chi > 4800,
Z_psi > 4560, Z_eta > 3900 GeV). registry/data/pdg_review_2024.csv: rho_0 = 1.00031(19), the electroweak review,
sec. 10.7, eq. 10.87a (the review's own page 34; tests/particles/test_measured.py lists the row).

(c) GREEN for rho, the prediction held. w^6 is the identity on periods 1, 2, 3 and period 5 on the ring; a neutral
    Higgs root's w^6 orbit is five roots with one plane part and ring parts summing to zero (exact: ring_sum = 0,
    mixing block 0). With all eight Cartan directions as gauge fields, from the bracket:
        m_W^2 = 1/2,  m_Z^2 = 4/5 (the Z alone in the plane),  rho = (1/2)/((4/5)(5/8)) = 1   (PDG 1.00031(19): 1.6 sigma),
    the photon A = W3 + B and the two neutral gluons the only massless Cartan directions, Q kept at every vertex with
    each of the five roots, E_-v (C) the same spectrum. RED, as predicted: the ring's four directions get masses at the
    weak scale, exactly
        m^2 = 1/(5 phi^2) (twice), phi^2/5 (twice);  m/m_Z = 1/(2 phi) = 0.309, phi/2 = 0.809
    (trace 2 (phi^-2 + phi^2)/5 = 6/5, the ring's share of |v|^2 = 2), against the PDG's floor 3900/91.19 = 42.8. RED, as predicted: the orbit holds
    3 Higgs-shaped roots (L = 0) and 2 lepton-shaped (an Lbar on a pair with k0, L = -1): the vacuum carries lepton
    number. RED: five roots on five pairs of places, not one doublet. GREEN (fact): no condensate of the six
    Higgs-shaped roots alone can cancel its ring part (each has a positive product with their mean), so rho = 1 with
    a light ring needs lepton-shaped roots in the vacuum.
(a) GREEN, as predicted: the ring holds 20 roots, an A4 (closed under the sums that are roots); 20 more are orthogonal
    to it (the SM's 8 among them), the other 200 have ring parts 4/5 or 6/5 (E8 > SU(5) x SU(5)', Slansky 1981). The
    ring's 20 are four orbits of the tick, five each; each orbit as a condensate leaves the SM's twelve generators
    massless (spectrum {0: 12}) and gives the ring masses (3 - phi)/5 and (2 + phi)/5, twice each, the same for every
    orbit (no choice is put in). With one Higgs root (its ring part mixes the Z) and the ring's orbit at weight lambda
    each, rho > 1 falling as lambda grows: rho - 1 = 1.094, 0.0844, 0.00804, 0.000800, 0.0000800 at lambda = 1, 10,
    100, 1000, 10^4, i.e. rho - 1 -> 4/(5 lambda) (computed in digits), as the PDG says heavy Z' do (rho_0 > 1 through
    mixing). RED: the scale lambda is not read from the structure. A guide only (a fit, not a result): the Z' floor
    needs 5 lambda (3 - phi)/5 / (4/5) > 42.8^2, lambda > 1060, where rho - 1 = 7.5e-4, 2.3 sigma above the PDG's
    rho_0; with (c)'s orbit vacuum the mixing is zero and rho = 1 at any lambda.
(b) GREEN (fact), as predicted: the 200 mixed roots carry 30 ring parts (the weights of SU(5)'s 5, 5bar, 10, 10bar),
    20 classes of 5 roots and 10 of 10, each class on one set of ring places: the ring's charges are the places (family
    numbers and SO(10)'s X). RED, as predicted: every candidate vacuum root has 6/5 on the ring; read as global charges
    they are broken by the vacuum and leave Goldstone bosons.
(d) The carriers of run 1804: FAILED prediction. tau_j - tau_k are roots with parts on every clock, squared parts on
    periods (1, 2, 3, 5) = (1/30, 1/2, 2/3, 4/5), (2/15, 0, 2/3, 6/5) or (3/10, 1/2, 0, 6/5): the copies (reading B) are
    not the tick's ring. The steps of space of run 1804 do not come from the ring. No scale for the chain: red.
(e) e1 GREEN: the SM's rank 4 is exactly periods 1, 2, 3 (B, W3, the two neutral gluons have no ring part) and the ring
    is 4 = LINKS = YEAR/DAY, w's eigenvalues on it zeta^k, k = 1, 2, 3, 4, one Galois orbit. e2 RED: link_map(YEAR) has
    rank 0 on the ring (over a year it reads only the day sum; the ring's period 5 cancels on every link); the
    Minkowski test RED: the ring's form has signature (4, 0), the links' eta = 1 - J (3, 1), so no linear reading of
    the ring is a 4-momentum with its invariant; e4 RED: any linear reading negates E under a -> -a, so particle and
    antiparticle would carry opposite energies (CPT); GREEN beside it: the modem's energy move, a day's sum of
    squared bits, is C-even and holds exactly 6 |P_5 a|^2 from the ring (clock_energy). e3 RED while e2 is.

Which candidate the tests favour: (c) the tick's orbit is the only one that gives rho = 1 exactly with the whole
Cartan, and it is forced up to the orbit (w^6, the tick's period-5 power); its price is a ring at the weak scale and a
vacuum with lepton number. (a) is what makes the ring heavy, consistent with the PDG's sign (rho_0 > 1 from mixing),
but its scale is free. Together, (c) + (a): rho = 1 exactly at any ring scale, the ring heavy at the free scale u.
(b) and (e) are disfavoured as they stand: (b) leaves Goldstones; (e) meets a positive definite form where momentum
needs Minkowski's, a C-odd energy, and a year that reads nothing of the ring.

What this means for run 2743 (the meetings emitting the unseen part of H_a): with the ring heavy, a meeting's light is
the projection of H_a on A (and the neutral gluons); its ring part (6/5 left electron, 4/5 right) goes to the ring's
heavy bosons, of masses fixed by the ring's vacuum: virtual at low energy, so e+ e- -> gamma, Z only below the ring's
scale. If the ring is read as the links' instead (e), today's modem does not carry that remainder anywhere.

## Slips

- test_the_rings_charges_are_the_places was rewritten before any green (the first form keyed classes by kind and
  hand; the target, the ring's charges are the places, unchanged; now with Slansky's counts).
- test_the_six_higgs_roots_share_one_x_part first called a ring_mean_part that would have needed the copies' names;
  rewritten before green to the cone test (each ring part has a positive product with the mean). piece_norm_of was
  dropped for the existing piece_norm (it takes any vector).
- The carriers test (d, e) was first written as passing; it failed (prediction failed) and is now an expected failure
  stating the target. The Minkowski test and the four-orbits check were written after the module; their red was never
  seen before the code (the Minkowski one is an expected failure from the start).
- _rho first took the Z as the one massive direction with a plane part; with a heavy ring three have one: it now takes
  the most plane-like (before green of that test).

## Limits

- Masses are read with one coupling and |Phi| = 1; ring masses in digits where irrational (in phi exactly by hand).
- Which Higgs root starts the orbit is the caller's (the first neutral Higgs root); all six give orbits of five.
- No potential: why the vacuum is an orbit, and the ring's scale, are not read. The lepton-shaped part of the orbit
  vacuum is a sneutrino-like condensate the PDG does not see.
- Tests run: test_ring_heavy, test_condensate, particles/test_measured, test_sides, test_config, test_numbers,
  test_turn, test_targets, test_procedure.
