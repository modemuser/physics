# run2180: the zoo on the map by charges: kaons, the two meson nonets, baryons as three quark roots, the 248 against what is observed (9 Dec 2026)

A subagent's run to a brief (9 Dec: 'I am not excited for particles ... any new postulated particles that should
have been observed are a thing to solve ... your whole particle zoo that physics describes, we should be using and also
integrating and explaining from our framework's perspective'; put the kaons on the map as the pions were).
`predictions.md` (closed before `run.py` was written), `run.py` (about a minute;
`PYTHONPATH=. .venv/bin/python sims/run2180/run.py > sims/run2180/out.txt`), `out.txt` (352 lines), `results.json`,
`err.txt` (empty, exit 0), `draft_record.json` (three drafts), `diamonds_proposed.json` (five). Nothing outside
`sims/run2180/` touched; nothing filed; no git; nothing fetched. 41 checks, none failing in the final script.
Setup copied from `sims/run2177/run.py`. Exact integers and Fractions. Standard order of the nine reflections.
Labels: the tick's frame (reading A, CRY-1885, CRY-1931) unless said; reading B twice: via the Weyl element g of
CRY-1567 and with `old_label` as it is (CRY-213).

    still five e_0..e_4 (0, 1, 2 colour; 3, 4 weak), ring f_k, each summing to 0, |e|^2 = |f|^2 = 4/5, products -1/5
    u_L(k) = e_c + e_3 + f_k     d_L(k) = e_c + e_4 + f_k     u_R(k) = e_c + e_3 + e_4 - f_k     d_R({a,b}) = e_c - f_a - f_b
    place h_k = e_3 + e_4 + f_k   changer c = e_3 - e_4   proton root {a,b} = e_3 - f_a - f_b   neutron root {a,b} = e_4 - f_a - f_b

(the formulas are by hand; every statement below is asserted on the roots in `run.py`.)

## Searched first
`registry.py find` / `seen.py`: kaon 0 (run 2177's P8, a naming); strange 0; baryon (MAT-111, MAT-140, CRY-155: colour
singlets on the old map); octet (Dirac's, none of flavour); decuplet 0; hyperon 0; Delta, eta (none a particle);
meson nonet 0; three quarks (CRY-1097, CRY-1132: no binding; CRY-1738: colourless threes as bodies at E12, older
labels; DECK-PLAN one by-hand line); eightfold 0; pairing / even-even (CRY-1921, CRY-1926); giant dipole 0;
hypernuclei 0. Built on CRY-1931 to CRY-1933, CRY-1885, CRY-1886, CRY-975 to CRY-981, CRY-1622, run 2179.
Not on file: any kaon; any sum of three quark roots in the tick's labels; E8's classes against the observed zoo.

**Convention C1 (needed for 'the d_R of generation j'; checked, not chosen freely).** A right-handed down quark is
named by a PAIR of ring places, so 'ring place = generation' does not name it. With one place k0 left out, the roots
Q(j), u^c(j), e^c(j), d^c({j, k0}), L({j, k0}) and the mover h_j - h_k0 are a sixteen (each has product 1 with ten and
0 with five of the others), for all 20 (k0, j): CRY-978's sixteens. So generation j holds d_R({j, k0}); 'strange' is
the d-type of another generation j'. **Via g this is exactly reading B's copy** (k0 = the place g sends to no matter;
places 2, 3, 4, 0 = copies 1, 2, 3, 4): asserted.

## STRUCTURE (exact)

**1. Mesons, q + qbar' of one colour.** The object depends only on (kinds, how the ring places overlap): 33 patterns.
A sum that is not a root is always a lattice vector of squared length 4 = two roots at right angles, in exactly 7 ways
(E8 has 2160 such vectors); never 'not in the lattice'.

    particle (content)        hand-keeping  L L~         R R~               hand-flipping  L R~       R L~          Q
    pi+ / rho+   (u dbar)     ROOT changer c          ROOT place h_k0       |v|^2 = 4               |v|^2 = 4         1
    K+ / K*+     (u sbar)     |v|^2 = 4: c + mover    |v|^2 = 4: h_k0 + mover   ROOT proton root    ROOT proton root  1
    K0 / K*0     (d sbar)     ROOT mover j' -> j      ROOT the opposite mover   ROOT neutron root   ROOT neutrino root 0
    K0bar, K-, pi-            the opposites
    pi0, eta, eta', rho0, omega, phi, sigma (q qbar of one flavour)
                              weight 0: a Cartan direction (below)              |v|^2 = 4 (u_L ubar_R, d_L dbar_R, s_L sbar_R of one generation)

    strangeness = the ring places:  K0 = h_j - h_j' ;   K+ (left) = c + (h_j - h_j') = p + nu in 3 ways = Q + Qbar in 3 ways
    hand-flipping K+ = u_L(j) + sbar_R(j') = the proton root on the two places that are not j, j', k0;  u_R(j) + sbar_L(j') = proton root {j, j'}

- **Hand-keeping**: the pion is ONE root for every generation (c on the left, h_k0 on the right), the neutral kaon is
  a root (a mover), **the charged kaon is not a root**: pion's root + mover, squared length 4. Ways: c 15, h_k0 12,
  mover 18 (CRY-1931); K+ 3 colours x 1.
- **Hand-flipping: reversed.** One-generation u dbar, u ubar, d dbar are NOT roots (|v|^2 = 4); the
  generation-changing ones are roots: nucleon and lepton roots. (CRY-1622's 'a mass triangle joins different places'.)
- Neutral directions (sum over colours, C1; shares of |v|^2 over Y, T3, places, colour | share along Q):

      pi0 / rho0   left  3 h_c                      18   0, 1, 0, 0          3/8
                   right 3 h_k0                     18   3/5, 0, 2/5, 0      3/8
      vector L + R                                  36   3/10, 1/2, 1/5, 0   3/4      axial R - L:  36, the same shares, 0 along Q
      u ubar + d dbar - 2 s sbar   left  3 h_c + 6 (h_j - h_j')    90   0, 1/5, 4/5, 0    3/40
                                   right 3 h_k0 - 6 (h_j - h_j')   90   3/25, 0, 22/25, 0  3/40
      u ubar + d dbar + s sbar     left 36: 3/40, 1/8, 4/5, 0 | 0      right 36: places only | 0
      s sbar (phi)  left 12: 1/40, 3/8, 3/5, 0 | 1/16    right 12: 1/10, 0, 9/10, 0 | 1/16    L + R: 12, 1/4 along Q
      u ubar + d dbar (omega)  left, right 30: 1/25, 0, 24/25, 0 | 1/40          L + R: 12: 2/5, 0, 3/5, 0 | 1/4

  The vector combination of the rho0 has 3/4 of its length along charge and the axial one (the pi0's) none.
- Vector against pseudoscalar: nothing in a sum; rho and pi are the same vectors. Only handle: the textbook bilinear.
- **Reading B**: via g everything above is unchanged (an isometry; asserted). With `old_label` as it is (48 quark
  roots, 4 copies): the same headlines, 12 of 12 and 36 of 36 in each line: u dbar of one copy = the W (left), one
  D5 root (right); d sbar across copies = a 'room carrier' root; u sbar across copies |v|^2 = 4; hand-flipping: one
  copy never a root, two copies always a 'Higgs-type' root. **No meson headline changes in B.**

**2. Baryons, three quark roots of three colours** (25^3 = 15,625 threes; 99 patterns, one object each).
Totals: roots 5070 (p 840, n 840, place 450, mover 1560, nu 540, e 540, -place 180, c 60, -c 60), zero 210,
|v|^2 = 4: 5790, 6: 3420, 8: 1110, 12: 25. The roots met are ALL 72 colourless roots. Ways a root: proton and neutron
root 84 (18 as L L L + 66 as u_L u_R d_R / u_R d_L d_R), place 90, mover 78, changer 60, electron and neutrino root
54, opposite of a place 36.

    u_L(a) u_L(b) d_L(c) = e_3 + f_a + f_b + f_c :  a root iff a, b, c are DIFFERENT, then the proton root of the two places NOT used
                                                    (one generation: |v|^2 = 8; a place twice: 4)
    u_L(k) u_R(k) d_R({a,b}) = e_3 - f_a - f_b    :  the proton root {a, b}: a left and a right up quark at one place cancel the place

    one generation (C1), all 60 (k0, j, j'):                     root on hands                      else
    p / Delta+        uud    u_L u_R d_R = proton root {j,k0};  u_L u_R d_L = place h_j             |v|^2 4, 8
    n / Delta0        udd    u_R d_L d_R = neutron root {j,k0}; u_L d_L d_R = mover h_j - h_k0      4, 8
    Lambda / Sigma0   uds    u_R d_L s_R = neutron root {j',k0}; u_L d_R s_L = mover h_j' - h_k0    4, 6
    Sigma+            uus    u_L u_R s_R = proton root {j',k0};  u_L u_R s_L = place h_j'           4, 8
    Xi0               uss    u_R s_L s_R = neutron root {j,k0} (THE NEUTRON'S OWN ROOT); u_L s_L s_R = mover h_j - h_k0   4, 8
    Delta++           uuu    none (Q = 2; no root has |Q| > 4/3)    least 4: u_L u_L u_R = 2 e_3 + f_j = h_j + c; L L L and R R R: 12
    Delta-, Omega-    ddd, sss   none                                4 (L L R, L R R), 12
    Sigma-, Xi-       dds, dss   none                                4, 8

- **The line runs by charge, not by octet against decuplet**: Q = 1 or 0 has a root on some hands (always hand
  content L R R or L L R, never three of one hand in one generation); Q = 2 and Q = -1 never. Delta+ and Delta0 are the
  proton's and neutron's vectors (same content): the decuplet is not visible in a sum.
- A sum forgets: Xi0 and the neutron are the same root; Sigma+ is 'the proton of the other slot'.
- With the three d at different places (not one generation) ddd IS a root: -c (L L R), an electron root (L R R), the
  opposite of a place (R R R). uuu never, at any places.
- **Reading B** (`old_label` as it is, 16^3 threes): the same: one-copy uud a root on L L R (B's e^c) and L R R
  (B's positron-type doublet member), udd on L L R (nu^c) and L R R; L L L of one copy never, of three different
  copies always a root; uuu never; one-copy ddd never. **No baryon headline changes in B.**

**3. The 248 by class (A), with what is observed** (observed column: textbook, from memory). P_k = h_k - s5/5.

    class                 count  colour  Y      T3     Q            P_k (sorted)             observed
    proton / neutron root 10+10  1       1/2    +-1/2  1 / 0        2/5 x3, -3/5 x2          as anti-doublets: 3 lepton doublets + a Higgs-type; 10 pairs here
    electron / neutrino   10+10  1      -1/2    -+1/2  -1 / 0       the opposite             the same
    place, -place         5+5    1      +-1     0      +-1          4/5, -1/5 x4             e^c: 3 observed, 5 here
    mover                 20     1       0      0      0            1, -1, 0, 0, 0           NONE (sterile-neutrino type)
    changer               2      1       0     +-1     +-1          0                        W+-
    left quarks Q, Qbar   30+30  3, 3b  +-1/6  +-1/2   2/3, -1/3    as place                 3 generations; 5 places here
    right up u_R, u^c     15+15  3, 3b  +-2/3   0      +-2/3        as -place                the same
    right down d_R, d^c   30+30  3, 3b  -+1/3   0      -+1/3        as a nucleon root        3 observed; 10 pairs here
    gluon                 6      8       0      0      0            0                        gluons
    X                     12     3b, 3  +-5/6  +-1/2   +-4/3, +-1/3 0                        NONE (SU(5)'s (3, 2, 5/6))
    Cartan 8: Q (photon), Z-type 6Y - 10 T3, colour's two (gluons), the places' four: NONE observed for the four

  Carried by: Q 194 roots, Z 208, colour 168, the places' four **220** (all but changer, gluons, X).
  What each unobserved class does to the nucleus picture's matter (products with the 20 nucleon roots):
  - **X**: product +-1 with 10 of the 20 nucleon roots each; nucleon root + X = a right-handed down-type quark root,
    lepton root + X = its antiquark, place + X = a left quark. Coloured; no places' charge. Nucleon roots ARE charged
    under it: it is not hidden by neutrality; what hides it can only be colour (or a mass).
  - **movers**: product +-1 with 112 roots; added to a root they keep its kind and change only the ring place
    (asserted on all); neutral to Y, T3, Q, colour. As roots they are the K0-type mesons of section 1 and the slot
    changes of the nucleus (CRY-1919): they are not extra in the nucleus picture, only in the particle names.
  - **the places' four**: every matter root carries them (nucleon roots 2/5, -3/5: they read the slot, CRY-1933).
  - **the surplus of places**: with C1 and three of the four copies: 18 of 30 Q, 9 of 15 u_R, 9 of 30 d_R, 6 of 20
    L, 3 of 5 e^c are the observed three generations. The rest (a fourth copy, the left-out place, six pairs) is the
    largest unobserved part by count: 55 of 100 matter-type roots of one sign (110 of the 200; by hand from the counts above).

**4. Nuclei, one line each.**
- Holes: the 20 nucleon roots sum to 2 s5, so (Z, N) <-> (10 - Z, 10 - N), S -> 2 s5 - S (run 2174; asserted).
- Slot twins W^5 a are p_S and n_S (UNLIKE; two like roots never share a slot): product +1, |p_S + n_S|^2 = 6,
  (Y, T3, Q) = (1, 0, 1): not closed. Two LIKE roots on disjoint slots (15 pairs a kind): p_S + p_T = h_e + c,
  n_S + n_T = h_e - c (e the fifth place), |v|^2 = 4, the same vector for all three ways of pairing the four places
  and with the places' charge of h_e alone: a like pair forgets its slots. pp + nn at one e = 2 h_e (the closed four).
  p p is the Delta++'s vector, (Y, T3, Q) = (1, 1, 2).
- The changer on a whole set: sum over members <a, c> = Z - N (2000 random sets); -c can be added exactly to the
  proton roots whose slot twin is absent: the collective sum is the neutron excess, blind to slots.

**5. Even-even ground states** (`registry/data/iaea_ground_states.csv`, 3386 rows): 859 even-even (Z, N > 0); jp is
'0+' on 849, '(0+)' on 1 (He-10), empty on 9 (Be-14, S-48, Ti-38, Ni-82, Hg-174, Rn-230, Pu-230, Cf-236, No-248).
So 850 of 850 with an entry, one of them tentative. No other value occurs.

## GUIDE (masses from memory, marked; nothing fitted)
pi+- 139.57, pi0 134.98, K+- 493.68, K0 497.61, eta 547.86, eta' 957.78, rho 775, omega 782.7, K*+- 891.7, K*0 895.6,
phi 1019.46 MeV. 'Root / two roots / Cartan' does **not** order them: hand-keeping, K0 is a root and K+- two roots, 4 MeV
apart with K0 the heavier (K*0 likewise); pi0 (Cartan) and pi+- (root) 4.6 MeV; and on the flipping hand the order
is reversed (K a root, pi two roots). Baryons: in the multiplets Sigma and Xi the member with no root (Sigma-, Xi-)
is the heaviest (1197.45 > 1189.37; 1321.71 > 1314.86), but Delta++ (no root) is not heavier than Delta+: no rule.

## READING (kept apart)
- The textbook (from memory): the vector current qbar gamma q keeps the hand, the scalar and pseudoscalar densities
  flip it. Read so, the vector nonet (rho, K*, omega, phi) sits on the 32 joining roots' side and the pions and
  kaons as fields, with the sigma, on the 40 doublet roots' side (CRY-1931 said this for the pion). Then 'rho+- is
  the changer or a place, K*0 a mover, K*+- two roots', and 'the kaon field is a nucleon or lepton root, the pion
  field two roots'. A reading: a root holds no spin.
- 'Strange = another ring place' makes the neutral kaon the nucleus's slot change (a mover). The charged kaon is
  then a slot change together with a change of kind: two steps.
- By hand, not computed: a root's part on the ring is antisymmetric in three places (run 2179's Lambda^3); with
  colour antisymmetric, Fermi statistics would leave weak doublet and spin 1/2 for three left-handed quarks.
- Problems to solve, not predictions: X (felt by nucleon roots, coloured); the places' four neutral directions
  (felt by all matter; 'position and charge are one count', CRY-1886, would read them as a label of the slot, not a
  force: not shown); the two surplus ring places.

## Predictions: held and FAILED
Held: P1 (pi+ one root a hand; K0 a mover; K+ squared length 4, 7 ways), P2, P3, P4 (no ordering), P5, P7 (objects by
pattern; uds L L L not a root), P8 (B the same; copy 4 too), P9, P10, P11 (850, with one in brackets).
**FAILED**: (a) P1's 'eta-like = 6 x a mover's direction': the textbook's u ubar + d dbar - 2 s sbar is
3 h_c + 6 (h_j - h_j'); 6 x the mover is the difference of two WHOLE doublets. (b) P6's 'Delta- is a root on some
hands': true only with the three d at different ring places; in one generation ddd is never a root. (c) Not
predicted: on the right hand K0 is the OPPOSITE mover (right-handed quarks carry -f); Xi0 = the neutron's root;
no Q = -1 baryon of one generation is a root; the like pair's sum is the same for the three pairings.

## Slips
- The first check of C1 asked for 9 ones and 5 zeros on all 15 roots; five of them have 10 and 4 until the mover is
  added. Restated with the mover. I also wrote 'from j to k0': it is h_j - h_k0.
- A label said 26 patterns (33); a guessed right-hand eta direction (9 h_k0 + ..) was wrong and failed its own
  check: corrected to 3 h_k0 - 6 (h_j - h_j'). The even-even check first failed on '(0+)' and empty entries: restated.
- 'A mover acts on 114 roots' is 112 besides itself and its opposite (114 is CRY-1933's count with them).

## Limits
- Charges and sums of roots only: no spin, parity, statistics, binding or mass. A sum of three roots is not a state.
- T3 is weak isospin (left hand only); the textbook's flavour SU(3) is not a symmetry used here; C1 is a convention
  from the sixteens, the same as B's copy via g, but which place is left out and which three of four copies are the
  observed ones is not given. Up-type quarks of the second generation (charm) were not tabulated.
- Standard order only. Masses from memory. No hostile read.

## New relative to which record
CRY-1931 (q + qbar sums: 72 = 32 + 40 by hand; pi+ = changer; 'c + mover never a root'; the mover has K0's shape):
adds what the non-root sums ARE (squared length 4, two roots, 7 ways, which pairs), the convention C1 that names a
right-handed down quark's generation and its identity with B's copy, the reversal between the hands, the neutral
directions of the two nonets by blocks, and that nothing changes in B. New altogether: sums of three quark roots
(all 72 colourless roots; the rules by hand and place; which baryons are roots); the 248 against the observed zoo
with what nucleon roots feel; the like pair = place +- changer. CRY-1738 had colourless threes as bodies at E12 in the
older labels, not as roots. Run 2179's 'a proton root is a triple of places' is here u_L u_L d_L on three places.

Next computation: the bracket's sign on the two ways a one-generation proton root is made (u_L u_R d_R against the
three-place u_L u_L d_L), i.e. whether [e_uL, [e_uR, e_dR]] summed over colour orders adds or cancels.
