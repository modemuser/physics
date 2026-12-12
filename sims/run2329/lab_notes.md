# Run 2329: what two connected E8s exchange between nucleons (the signs of the nuclear force)
The aim (the whole atom): law_nuclear_cluster_formula is borrowed, with two fitted scales (PAIR 5.28, UNIT 1.03 MeV).
Before any scale, the force's structure: which pairs attract, which repel, and why proton and neutron bind alike.
## Searched
registry 'nucleus connected E8', 'deuteron binding', 'nuclear table binding', 'neutrino holds nucleus', 'unit layers
nucleon' (none); 'deuteron', 'nucleus', 'helium', 'changer', 'nuclides': CRY-1834 to CRY-2053 (9 to 10 Dec), among them
CRY-1868 (closures as an exact count), CRY-1872/1873 (five places, 10 proton and 10 neutron roots, changer c, 30 closed
fours; code light.nucleus.nucleus_objects), CRY-1885 (proton/neutron roots are a lepton anti-doublet, c the W),
CRY-1869/1870 (the binding formula, 10 B(d) against the asymmetry coefficient), CRY-1892 (2.80 MeV a link),
CRY-1911 (frame quantities fail), CRY-1983/1993 (attractive scalar and repulsive vector, both put in, give Mayer and
Jensen's closures), CRY-2019/2021 (Strutinsky from the walk loses on the chart). Memory: neutrino holds the nucleus,
light holds atoms; the connection between pixels is E8 again.
New here: run 2324's rank rule (rank k carries (-1)^(k+1)) applied to the nucleon roots' own couplings.
## Put in
- What passes between two nucleons is an exchange along a coupling read off the roots (as light reads charge):
  nucleon number b(r) = (1/3) sum_places <r, h>, kind tau(r) = -<r, c>; the rank of each exchange (1 or 2).
## Predicted
N1. Every nucleon root has sum_places <r, h> = 3, so b = 1 for proton and neutron alike; tau = +1 proton, -1 neutron;
    light's charge is q = (b + tau)/2 on every nucleon root (Gell-Mann and Nishijima, read off E8).
N2. Signs (exchange.interaction): rank 1 along b repels every nucleon pair alike (a vector); rank 2 along b attracts every
    pair alike, at 3/4 of the rank-1 size for equal coupling (a scalar); so the nuclear force is charge independent:
    pp, pn, nn take the same scalar and vector. Rank 1 along tau: pp, nn repel, pn attracts.
N3. Over all pairs of Z protons and N neutrons: scalar and vector go as A(A - 1)/2, the kind exchange as
    sum tau_a tau_b = ((N - Z)^2 - A)/2: the (N - Z)^2 of the asymmetry, with the sign that favours N = Z; light's push
    as Z(Z - 1)/2. These are the forms of the formula's terms (units, kind, push), with every sign forced.
N4. pn lies lowest of the three pairs (by the kind exchange), as the deuteron is the one bound pair. Spin not included.
## Results (matter.nucleon_force; tests/test_nucleon_force.py; run.py, out.txt)
- Slip: the code first read kind as -<r, c> after matter.nucleus's comment ('c has product -1 with every proton root');
  screen.U2, which light.nucleus uses as c, has +1. Read as +<r, c>; matter.nucleus's comment states the other sign.
- N1 HELD: b = 1 on all 20 nucleon roots; tau = +1 on the 10 proton roots, -1 on the 10 neutron roots; light's charge
  is (b + tau)/2 on all 20 (1 and 0).
- N2 HELD on every pair of the 20 roots (190 pairs): b rank 1: +1 for pp, pn, nn; b rank 2: -3/4 for all; tau rank 1:
  +1 pp, -1 pn, +1 nn; tau rank 2: -3/4 for all; light: +1 pp, 0 otherwise.
- N3 HELD exactly at (1,1), (2,2), (8,8), (26,30), (82,126): b rank 1 A(A - 1)/2; kind ((N - Z)^2 - A)/2 (-1, -2, -8,
  -20, +864); light Z(Z - 1)/2.
- N4 HELD as a sign: pn lies 2 g_tau^2 below pp and nn. Spin not included (the deuteron is a spin triplet).
- Switch-over: matter.nucleus's push takes its sign from light.exchange.sign; test_nucleus 23 of 23, mean miss 1.69 MeV
  over 2540 nuclides, unchanged.
## What it says
What two connected E8s exchange between nucleons reads off the nucleon roots as light reads charge: nucleon number, kind
and charge, q = (b + tau)/2. With the links' rank rule every sign of the nuclear force is forced: a scalar that attracts
and a vector that repels, both blind to charge (the published sigma-omega picture of nuclear matter, Walecka), a kind
exchange that favours N = Z with the (N - Z)^2 of the asymmetry (the rho), and light's push between protons.
CRY-1983/1993 put the attractive scalar and repulsive vector in to get Mayer and Jensen's closures: their signs now come
out. The forms are those of the binding formula's units, kind and push terms.
## Not found here
The strengths and ranges (and so PAIR and UNIT): law_nuclear_cluster_formula stays borrowed. Saturation needs the
vector shorter-ranged or heavier than the scalar, or the reverse in the walk's terms; that is the next question. Spin.
The formula's kind term counts bits, log2 C(A, A/2) - log2 C(A, Z), not ((N - Z)^2 - A)/2: equal to leading order in
(N - Z)/A, not switched.
