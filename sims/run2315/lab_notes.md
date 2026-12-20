# Run 2315: which roots can stand
Asked (12 Dec) to proceed with run 2315 (the standing set, after run 2314 showed it decides whether charged leptons are massive).
## Searched
`registry.py find` / `seen.py`: "standing roots", "vacuum stand tick", "which vacuum", "Higgs from the tick", "Higgs vev
tick", "corner amplitudes", "Higgs doublet E8", "electroweak breaking ring": nothing but CRY-1073 (speeds, unrelated).
The earlier work is runs 2299 to 2314 (not yet in the registry): the neutral L, Lbar chosen by hand since run 2299;
run 2313 forced the order-30 lift; run 2314 showed the ring roots decide the charged leptons' rank.
## What is tested
A standing set U is a set of roots whose corners M_U = sum_h c_h M_h enter every meeting. Under the lifted tick
(order 30) every orbit of S^6 (one ring step, forces fixed) carries an amplitude (S^30 = 1), so the tick alone allows
any union of S^6 orbits. What can select among them, each a check the structure or an observation supplies:
1. Colour and charge stay unbroken (observed: massless photon and gluons): every standing root has Q = 0 and no colour.
   Checked directly: a gluon root g is massless iff g + h is no root for every h in U; the photon iff Q(h) = 0.
2. The standing roots stand still among themselves: no two of them sum to a root (else their own corners move them).
3. The weak bosons get a mass (observed): some h in U with W + h a root.
4. No massless charged lepton (observed): the 15 x 15 charge -1 table (10 L, 5 e) has full rank.
5. The full tick (not only S^6) keeps U: U is a union of S-orbits.
## Predictions (before running)
P1. The Q = 0, colourless roots are 40: neutral L 10, neutral Lbar 10, ring 20; as S^6 orbits 2 + 2 + 4 = 8 orbits of 5.
P2. Criterion 5 fails for every set inside these 40: the full tick swaps weak isospin, so neutral L goes to charged L.
P3. Gluons massless for every union of the 8 (colour singlets); the X bosons get a mass wherever neutral L stands.
P4. Criterion 2 rules out L with Lbar of the same orbit pair? Not predicted with confidence: guess some L + ring sums
    are roots (both carry ring places), so neutral L and ring roots cannot both stand.
P5. W massive needs a neutral L (or Lbar) orbit; ring roots alone leave W massless.
P6. If P4 holds, criteria 2, 3, 4 together have no solution: one more thing must stand (or the ring's mass comes
    through a second order), which would itself be the finding.
Relative amplitudes between orbits are a freedom (c = +1 at each orbit's seed); rank and masslessness are read with
generic amplitudes (random positive per orbit) so they do not hang on that choice.
A thought during the run (12 Dec): down = electron makes some sense: hydrogen is uud + e; d and e belong
together; the neutrinos and the Higgs also fill slots. In SU(5): d^c and L = (nu, e) are one 5bar, so one coupling
gives m_d = m_e; the same multiplet makes each family's charges add to zero, so Q(uud) + Q(e) = 0 exactly (hydrogen is
neutral; measured to ~1e-21): a target for the one label set. Added to this run: neutrino masses per standing set,
and which slots the standing roots themselves fill.
## Results (`out.txt`; test tests/test_masses.py::test_two_standing_doublets)
Columns of the table: inner = pairs of standing roots that add to a root; gl, W, X = gauge roots h moves (massive);
e5 = rank of the electron block e x L(-1); dn15, up15 = ranks of d x Q(-1/3), u x Q(2/3); nu = L(0) x L(0);
nu-ring = ring x L(0). Amplitudes generic (random positive per orbit).
- P1 HELD: 40 roots; 8 orbits of S^6 of 5 each: 2 neutral L, 2 neutral Lbar, 4 ring.
- P2 HALF WRONG: the full tick keeps the 4 ring orbits (on them it is the ring step); it takes neutral L to charged L
  (its orbits there have 10 roots, L(-1) and L(0)). So under the full tick only ring roots can stand.
- P3 HELD: no gluon is ever moved; each L or Lbar orbit moves 3 X roots (6 with both kinds) and one W root.
- P4 HELD: a ring orbit and an L (or Lbar) orbit always add to roots (L + ring = L); each ring orbit moves itself
  (5 sums inside it).
- P5 HELD: the W is moved only where L or Lbar stands.
- P6: as written, no set meets 1-4. But criterion 4 as I wrote it was wrong (a SLIP, also in run 2314): the 15 x 15
  table counts the ring's family hops (L to L, e to e at another place) as if they were masses. Read with the
  electron's own block (e x L(-1)) instead, the sets meeting 1-4 are exactly: one neutral L orbit, or both.
## What the table says
                  standing alone       electron e5   down    up     neutrino (ring x L0)
  neutral L       (H_d)                5 of 5        15/15   0      0
  neutral Lbar    (H_u)                0             0       12/15  10 (Dirac, with the ring roots)
  ring roots                           0             0       0      0 (only family hops)
- The standing doublet splits in two, as in two-Higgs-doublet models (and supersymmetric SU(5)): the neutral L gives
  the down quark and the electron their masses (one coupling: m_d = m_e, d and e belong together); the neutral
  Lbar gives the up quark (three k = 0 zeros) and a Dirac mass pairing L(0) with the ring roots, as H_u does for nu.
- Each doublet stands still alone (no two of its roots add to a root). Together they do not: every sum of an L root and
  an Lbar root is a ring root, [E_L, E_Lbar] ~ E_ring. In the textbook this is the coupling H_u H_d S of a singlet S
  (the NMSSM's mu-term from a singlet); here the singlet is the ring's root, which also moves L around the ring.
- So the tick and stillness allow H_d alone or H_u alone, never both still; all three masses (u, d, e) need both.
  Open, and the next question: let them stand together and follow what their sum (the ring roots) does over a day;
  or find the order (second-order corners through the ring) that gives the up quark with H_d alone.
## Slip corrected
Run 2314's line "no massless charged lepton when the ring roots stand" is withdrawn: the full rank came from family
hops. The electron's mass needs a neutral L standing, in every set. (test_modem docstring corrected.)
## A lead (12 Dec, during the run): masses that add up
The proton mass is much bigger than the 3 quark masses added up; the same must be seen on the observer side, and there may be a
much simpler picture where the masses just add up. Published relative: the constituent quark
model (Gell-Mann, Zweig; De Rujula, Georgi, Glashow 1975): quarks dressed by their gluon cloud weigh about a third of a
proton each and the masses (and magnetic moments, mu_p/mu_n = -3/2) add up; the current masses (~2, 2, 5 MeV) are what
the gluons' energy hides. Lead: the machine side may carry constituent masses that add, the observer side the current
masses plus the field energy. Not tested. Also proposed: the electron in hydrogen (uud + e) would bring more weight to the
whole (not yet read into a test).
## Withdrawn by run 2316
The two-doublet reading (H_d, H_u) and "never both still": run 2316 read both directions of each block and the signed
count: one doublet and its conjugate gives every mass, and both stand still together in the signed count.
Ported 13 Dec: the logic now lives in physics.particles.feynman.standing_orbits and physics.particles.masses (standing_doublets, ring_orbits, mass_tables, dirac_masses, seesaw_*) (tests in tests/test_masses.py).
