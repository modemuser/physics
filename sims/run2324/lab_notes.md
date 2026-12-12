# Run 2324: why like charges repel, in code: the cloud's electric law from the links and the roots
The aim: move the cloud's borrowed electric law V = alpha q1 q2 G(r) (config law_electric_charges; the walkers type in
q_e q_p = -1 and Z) to found, except its strength alpha (already put in, fk_alpha).
## Searched
registry 'like charges repel' (CRY-859: Coulomb's sign from i^2; CRY-872, Lean: Gauss's law on the eight links;
CRY-1373), 'electric force sign' and 'photon exchange attraction' (none), 'coulomb sign spin one' (CRY-1202: Coulomb's
sign from the tick's bit, E = (3/2) g^2 g_a g_b K, no sign typed in; CRY-1204, run 1888: a source of rank k on the four
links gives E = -2 g_k^2 c_a c_b <s_a, s_b>^k K(r), like time-like sources repel for odd k and attract for even k; rank
two attracts all pairs alike; CRY-619 link phases), 'chronon pair charge light' (CRY-NEW-64: the photon's charge
operator sum_i <chi_i, a> = 6Y, <u2, a> = 2 T3, linear in the root). None of it is in the package. New here: the rule as
a package function on E12's own four null links (spacetime.link_gram), the rank read from the coupling's degree in the
root, the charges of electron, proton and nucleus from the roots, and the walkers' potential built from them.
## Predicted
E1. The form of the link space is E12's own Gram matrix of its four null links, I - J (0 on the diagonal, -1 off);
    a body's source s = (1,1,1,1)/4 has <s,s> = -3/4 (time-like); the sign for like charges at rank k is (-1)^(k+1).
E2. Light's coupling Q(a) = sum_i <chi_i, a>/6 + <u2, a>/2 is linear in the root (Q(a + b) = Q(a) + Q(b) on every
    corner a + b = c): rank 1, so like charges repel. A coupling quadratic in the root (rank 2) attracts every pair.
E3. Charges from the roots: electron -1, proton (u u d) +1, neutron (u d d) 0, so a nucleus of Z protons has Z.
E4. The walkers' pair potential built from E1-E3 (rank 1, strength alpha) equals the typed-in one on every
    configuration, so helium's and lithium's energies and clouds are unchanged; the ledger's law_electric_charges moves
    to found with only its strength put in.
E5. Not found here: the strength alpha, and why the source of a body is the average of its four links.
## Results (physics.light.exchange; tests test_light.test_like_charges_repel_from_the_links,
## test_the_walkers_meet_by_the_links_sign)
- E1 HELD exactly: the link form is E12's own link_gram(12) = I - J; <s,s> = -3/4; -2 <s,s>^k = -2, 3/2, -9/8, 27/32
  for k = 0..3 (3/2 is CRY-1202's number): like sources repel at odd rank, attract at even.
- E2 HELD: light's coupling light_charge (five chronon pairs and the W pair) adds at every corner of E8: rank 1; its
  square is rank 2.
- E3 reproduced, not new: q_e = -1, q_p = u + u + d = +1 from the roots (feynman_kac.bitstream_charges, run 2260).
- E4 HELD: the walkers' potential (manybody._potential_atom, feynman_kac.coulomb_potential) now calls
  light.exchange.interaction with the roots' charges; on 3,000 random configurations each for Z = 1, 2, 3 it equals the
  typed-in one exactly (difference 0.0), so helium's and lithium's energies and clouds are unchanged.
- Ledger: law_electric_charges moves from borrowed to found with its strength alpha put in; borrowed 8 -> 7, found 2 -> 3.
## Slip
- My first interaction() multiplied the charges at rank 2 too, which made e-p repel there; a rank-2 source is the
  coupling's own value (q^2 >= 0, or the inertia of CRY-1204), not q. Fixed before any use.
## Open (E5)
- The strength alpha (put in). Why a body's source is the average of its four links. The other users of the law
  (thermo.information, matter.atom, matter.hydrogen, pipeline, quantum.spin) still write the product directly.
- Rank 2 attracts every pair alike: the shape of gravity; whether its coefficient is the body's inertia (equivalence)
  is not shown here (CRY-1204: it does not follow).
