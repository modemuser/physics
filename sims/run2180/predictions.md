# run2180: predictions (closed before run.py was written; 9 Dec 2026)

Searched first: `registry.py find` / `seen.py` on kaon (0 records; run 2177's P8, a naming only), strange (0 on this),
baryon (MAT-111, MAT-140, CRY-155 old colour singlets), octet (Dirac's; none of flavour), decuplet 0, hyperon 0, Delta
(none a baryon), eta (none a meson), meson nonet 0, three quarks (CRY-1097, CRY-1132 no binding; CRY-1738 colourless
threes as bodies at E12, older labels; DECK-PLAN one by-hand line), eightfold 0, pairing / even-even (CRY-1921,
CRY-1926), giant dipole 0, hypernuclei 0. On file to build on: CRY-1931 (q + qbar sums, 72 = 32 + 40 by hand, pi+ =
changer, pi0 = h_c, 'c + mover never a root'), CRY-1885, CRY-1886, CRY-1933, CRY-975 to CRY-981, run 2179 (a proton
root is a triple of places). NOT on file: any kaon, any sum of three quark roots in the tick's labels, any list of
E8's classes against the observed zoo.

Coordinates I use by hand (tick's labels, reading A): still five weights e_0..e_4 (0, 1, 2 colour; 3, 4 weak), ring
weights f_k, each set summing to 0, |e|^2 = |f|^2 = 4/5, products -1/5.

    u_L(k) = e_c + e_3 + f_k,  d_L(k) = e_c + e_4 + f_k,  u_R(k) = e_c + e_3 + e_4 - f_k,  d_R({a,b}) = e_c - f_a - f_b
    place h_k = e_3 + e_4 + f_k,  changer c = e_3 - e_4,  proton root {a,b} = e_3 - f_a - f_b,  neutron root = e_4 - f_a - f_b

Convention C1 for 'the d_R of generation j' (from CRY-978's sixteens; to be checked as a sixteen in the run): fix one
ring place k0 left out; generation j != k0 holds Q(j), u_R(j), e^c(j), d_R({j, k0}), L({j, k0}). Strange = the d-type
of another generation j'.

P1. Mesons, hand-keeping (L with L~, R with R~): pi+ = one root for every generation (c on the left hand; the place
  h_k0 on the right hand); K0 = d sbar = the mover j -> j' on both hands, a root; K+ = u sbar = (pi+'s root) + mover,
  NOT a root: a lattice vector of squared length 4, a sum of two roots at right angles; I expect 7 ways as a sum of two
  roots (a norm-4 vector of E8 has 14 roots with product 2). pi0, eta, eta', and rho0, omega, phi: weight 0, Cartan
  directions: pi0(L) = 3 h_c, pi0(R) = 3 h_k0, eta-like = 6 x a mover's direction.
P2. Mesons, hand-flipping (L with R~): reversed. The same-generation sum (u_L(j) + dbar_R(j), u_L(j) + ubar_R(j),
  d_L + dbar_R of one generation) is NOT a root, squared length 4; the generation-CHANGING one is a root, a nucleon or
  lepton root (u sbar -> a proton root, d sbar -> a neutron root). So 'K is a root, pi is two roots' on the flipping
  hand: the reverse of P1. (This is CRY-1622's 'a mass triangle joins different places' seen again.)
P3. Vector against pseudoscalar: a sum of two roots holds no spin; rho and pi (same quark content) are the same
  vectors. The only handle is the textbook bilinear (from memory): vector current = hand-keeping, scalar and
  pseudoscalar densities = hand-flipping. Then vector nonet -> the 32 joining roots' side, sigma and the pseudoscalar
  densities -> the 40 doublet roots' side. A reading, not structure.
P4. Mass as a GUIDE: the pattern root / two roots / Cartan does NOT order the measured masses: K0 (a root) and K+-
  (two roots) are 4 MeV apart with K0 the heavier; pi0 (Cartan) and pi+- (root) 4.6 MeV. I expect no ordering.
P5. Baryons, uud: u_L u_L d_L = e_3 + f + f + f: a proton root exactly when the three ring places are DIFFERENT
  (the slot is the two places not used); all in one generation: squared length 8, no root. u_L u_R d_R = a proton root
  when u_L and u_R share the place: the one-generation proton is the proton root of slot {j, k0}, hands L R R.
  u_L u_R d_L = a place; u_L u_L d_R = the changer or changer + mover; u_R u_R d_R = a place when the four places
  differ; u_R u_R d_L never a root (Y = 3/2). So every Q = +1 colourless root (10 proton roots, 5 places, changer) is
  'uud' on some hands. Neutron udd in one generation: u_R d_L d_R = neutron root {j, k0}; u_L d_L d_R = a mover.
  Number of ways: not predicted.
P6. Delta++ (uuu, Q = 2): never a root (no root has |Q| = 2; largest is 4/3). Least squared length 4:
  place + changer = 2 e_3 + f (u_L u_L u_R). Delta- (ddd, Q = -1) IS a root on some hands: -changer (d_L d_L d_R),
  an electron root (d_L d_R d_R), the opposite of a place (d_R d_R d_R). Delta+ and Delta0: the same vectors as the
  proton and the neutron (same content): octet against decuplet is NOT visible in a sum. By hand only: a root's part on
  the ring is antisymmetric in the three places (Lambda^3 of five); with colour antisymmetric, Fermi statistics would
  leave weak doublet and spin 1/2 for L L L: a remark, not computed.
P7. Strange baryons: the objects depend only on the pattern of places, so Omega (sss) = Delta- moved to another
  place, Xi- = Sigma- with j and j' exchanged. Lambda / Sigma0 (uds) with all three left-handed and u, d in ONE
  generation: squared length 4, no root; with three different places a neutron root. Unsure which hands give roots.
P8. Reading B. Via g (CRY-1567) every sum, length and 'root or not' is the same (g is an isometry); only the
  generation name changes (copy 1..4 = ring places 0..3, the fifth place no matter). In the older labels as they are
  (48 quark roots, each copy with its own d_R): I expect the same headlines: K0 = d_L(i) - d_L(j) a root for all six
  pairs of copies, K+ squared length 4, pi+ one root per hand, one-copy hand-flipping sums not roots (no root has
  c_6 = 2 with c_7 = c_8 = 0), cross-copy ones roots. Not sure of copy 4.
P9. The 248 by class: 72 colourless = 20 + 20 doublet roots, 10 places and opposites, 20 movers, 2 changer; 168
  coloured = 150 quark type, 6 gluons, 12 X; 8 Cartan = Y, T3, 2 colour, 4 places. No observed counterpart: 12 X, the
  20 movers as roots (unless sterile neutrinos), the places' four directions; and the surplus of ring places (five
  against three observed generations: 2 of 5 of every matter class). X has product +-1 with nucleon roots (it turns a
  proton root into a d_R quark root): ordinary matter feels it; it is coloured. The places' four: nucleon roots carry
  2/5, -3/5 (CRY-1933): felt.
P10. Nuclei: slot twins W^5 a are p and n of one slot (unlike), product +1, sum of squared length 6. A LIKE pair on
  disjoint slots: sum = place +- changer (2 e_3 + f_e), squared length 4, the same vector as Delta++ for pp; its
  places' charge is that of the place e alone. sum over a set of <a, c> = Z - N.
P11. Even-even 0+: I expect the file to give all (850 of 850 as the brief says); not known to me.
Where I do not know: numbers of ways; the hands that give roots for uds; old labels' copy 4; the shares of the
neutral directions along Q.
