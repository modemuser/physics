# run2177: the pions on the map, and the photon as a Cartan direction on a level of the stack (9 Dec 2026)

A subagent's run to a brief (9 Dec: put the pions on the map, 'if we can deconstruct those pions into their
constituents in our framework, I think that could inform us'; the photon 'is not in E8. It's a combination of E8s, of
two, like where two meet ... the in-between of two meeting'; the gap: the neutrino mediates directly, the electron only
through the photon). `predictions.md` (closed before `run.py` was written), `run.py` (about 25 s;
`PYTHONPATH=. .venv/bin/python sims/run2177/run.py > sims/run2177/out.txt`), `out.txt`, `results.json`, `err.txt`
(empty, exit 0), `draft_record.json` (three drafts), `diamonds_proposed.json`. Nothing outside `sims/run2177/` touched;
nothing filed; no git. 29 checks, none failing in the final script. Setup copied from `sims/run2172/run.py`.
Labels: the tick's frame (CRY-1885), standard order of the nine reflections only. Exact integers and Fractions.

    Y = <x, s5>/6,  T3 = <x, c>/2,  Q = <x, Qdir>,  Qdir = s5/6 + c/2,  |Qdir|^2 = 4/3,  P_k = h_k - s5/5

## Searched first
`registry.py find` / `seen.py`: 'pion' (MAT-109 old map, a picture; nothing computed), 'meson' (CRY-155, old colour
singlets, open), 'quark antiquark' 0, 'Cartan photon' 0, 'imaginary root' 19 (E10 multiplicities; CRY-288 'mult 8 on
light'; CRY-942), 'delta multiplicity' 0; 'photon', 'lonely', 'light is a pair': CRY-1613, CRY-1631 ('the photon has no
place yet'), CRY-1705, CRY-1697, MAT-143 (|Q|^2 = 4/3), CRY-1919. Not on file: any sum of quark roots against the
nucleus's joining roots; a Cartan direction carried on delta; the neutral partners of the movers.

## STRUCTURE (exact; every line asserted in run.py)

**1. Mesons as sums of a quark root and an antiquark root.** Quarks = the 75 roots of colour 3 that are not X:
15 u_L, 15 d_L (name: one ring place k, one colour), 15 u_R (one place), 30 d_R (a PAIR of places); antiquarks their
opposites. Of the 75 x 75 sums: 75 zero (q with its own opposite: the Cartan element h_q), 1110 a colourless root,
150 a gluon, 4290 no root.
- The colourless sums that are roots are **all 72 colourless roots** (the E6 beside colour), and they split by hand:

      two of one hand (L with L~, R with R~):   exactly run 2176's 32 joining roots
          u_L(k) + dbar_L(k), one colour            = the changer c (W+)       15 ways      (Y, T3, Q) = (0, 1, 1)
          q_L(i) + qbar_L(j), same kind, i != j     = the mover between i, j   6 ways  \
          u_R(i) + ubar_R(j);  d_R + dbar_R         = the same mover           3 + 9   /    (0, 0, 0)     18 a mover
          u_R(k) + dbar_R({k, j})                   = the place h_j            12 a place   (1, 0, 1)
      unlike hands (L with R~, R with L~):       exactly the 40 doublet roots, 15 ways each
          u_L + dbar_R, u_R + dbar_L  = proton root (1/2, 1/2, 1);   d_L + dbar_R, u_R + ubar_L = neutron root (1/2, -1/2, 0)
          and their opposites = electron and neutrino roots

  So 72, not 32; the 32 are the sums that keep the hand, the 40 nucleon and lepton roots the sums that flip it.
  A, N - Z: changer (0, -+2), mover (0, 0), place (+-2, 0), nucleon roots (+-1, +-1).
- Three colourless kinds have Q = +1: the changer (1), the places (5), the proton roots (10). By charges the textbook's
  pi+ (isospin 1, no hypercharge, no baryon number) on LEFT-handed quarks is the changer and nothing else; the step
  u -> d on RIGHT-handed quarks is a place: u_R(k) - d_R({k, j}) = h_j. So 'u dbar' is the changer on one hand and a
  place on the other; one root carrying both does not exist (c + h_j is no root: <c, h_j> = 0).
- pi0: (h_u - h_d) of one place and colour = h_c; over three colours 3 h_c: the changer's own Cartan direction (T3),
  not a root and not a mover. The isoscalar partner: sum over colours of (h_u + h_d) at place k = 6 h_k - s5 = s5/5 +
  6 P_k (part Y, part the place's own direction); between two places 6 (h_k - h_l) = 6 h_mover (the eta's shape).
- A mover is q(place i) + qbar(place j), i != j. Ring place = generation in the tick's frame (CRY-975), so a mover has
  the textbook's shape d sbar (K0-like: neutral, colourless, changes generation), not u ubar - d dbar. A 'strange
  quark' there is the d-type root of another ring place. Charged and generation-changing (u(i) + dbar(j), i != j,
  = c + mover): never a root.
- Counts for two published decays, charges only: sum over colours of 2 T3 Q^2 on (u_L, d_L) = 3 (4/9 - 1/9) = 1 at
  each place, <h_c, Qdir> = 1; the changer is in ten closed threes c = p_S - n_S, one a slot (CRY-1886).

**2. The photon as a Cartan direction on a level.** E8's algebra built on the 240 roots with the sign
eps(a, b) = (-1)^(a^T E b), and its levels: [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x, y) K. Jacobi's
identity checked with the central term on 89,520 triples (not a proof; the identity is standard).
- (a) for all 240 roots and seven pairs of levels

      [e_(a + m delta), e_(-a + m' delta)] = -( h_a t^(m+m') + m delta_(m+m',0) K ),      h_a = the root a as a Cartan element

  (overall sign: the convention (e_a, e_-a) = -1). A root meeting its opposite gives its own Cartan direction on level
  m + m' and nothing else; m + m' is kept by the day (a climbs -f a day, -a climbs +f).
- (b) [Q t^k, e_b t^n] = Q(b) e_b t^(n+k) on all 240: the direction Q on a level acts on a root by its electric charge.
  h_a = (3/4) Q(a) Qdir + (part at right angles); share of |h_a|^2 = 2 along Q:

      3 Q^2 / 8:   place (e^c) 3/8,  proton root 3/8,  changer 3/8,  electron root 3/8,  u 1/6,  d 1/24,  X 2/3 and 1/24
                   mover 0,  neutron root 0,  neutrino root 0,  gluon 0          (194 roots charged, 46 not)

- (c) the eight directions = four blocks at right angles: Y (along s5, |s5|^2 = 30), T3 (along c), the places' four
  (P_k, <P_i, P_k> = delta_ik - 1/5, sum 0), colour's two. Photon = s5/6 + c/2; Z-type = s5 - 5c (charge 6Y - 10 T3 =
  -16 (T3 - (3/8) Q), the textbook's Z at 3/8). |h_a|^2 = 2 divides over (Y, T3, places, colour):

      place 6/5, 0, 4/5, 0     mover 0, 0, 2, 0     changer 0, 2, 0, 0     nucleon and lepton roots 3/10, 1/2, 6/5, 0
      u_L, d_L 1/30, 1/2, 4/5, 2/3     u_R 8/15, 0, 4/5, 2/3     d_R 2/15, 0, 6/5, 2/3     gluon 0, 0, 0, 2     X 5/6, 1/2, 0, 2/3

  **What couples to movers: the places' four and nothing else.** <h_i - h_j, P_k> = delta_ik - delta_jk. A nucleon
  root has P_k = 2/5 at the three places outside its slot and -3/5 at the two of its slot: P_k reads the slot. A mover
  meeting its opposite sheds h_m = P_i - P_j, whose charge on a nucleon root is +1, -1 or 0 exactly as the mover can
  or cannot move it (6, 6, 8 of the 20), the same on proton and neutron roots; 0 on the changer, gluons, X; it does
  not see Q, A or N - Z. Only the 20 movers shed places' directions alone.
- (d) delta = a_9 + theta is null, has product 0 with E8, and m delta = -m n_1: a whole multiple of ONE link of E12.
  The other three links are its images under the turn of the links (order 4): each link is a null imaginary root
  with eight directions. So 'a Cartan direction on level k' sits on the vector k n_1 (up to sign): null, one link,
  the same line as CRY-1613's light f n_i. But all eight directions sit on the same vector: which is the photon is
  E8's label, E12 does not see it.
- Run 2172's ten pairs of movers (frames differ by 4 n_j under the turn of four) are NOT a mover with its opposite:
  product -1, m - m' no root, squared length 6, P_k charges (2, -1, -1, 0, 0) or (1, 1, -2, 0, 0). Two different
  senses of 'one link's frame' (the turn of four's frames; the levels of the stack) that this run does not join.

**3. The gap, as a table** (sheds = shares of |h|^2 over Y, T3, places, colour on meeting its opposite):

      kind         Q     Z = 6Y - 10T3   P_k (sorted)                  sheds
      place        1      6              4/5, -1/5 x4                  6/5, 0, 4/5, 0     Q-share 3/8
      mover        0      0              1, -1, 0, 0, 0                0, 0, 2, 0         Q-share 0
      changer      1    -10              0                             0, 2, 0, 0         Q-share 3/8
      proton root  1     -2              2/5 x3, -3/5 x2               3/10, 1/2, 6/5, 0  Q-share 3/8
      neutron root 0      8              the same                      the same           Q-share 0

  Neutral carriers and what they see: photon 194 roots (every charged one, no mover, no neutron or neutrino root);
  Z 208; a mover's h_m 114 (12 nucleon roots, 12 lepton roots, 4 places, 14 movers, 72 quark roots; no changer).

## GUIDE (marked; nothing fitted)
Frames at E12 (turn of four, standard order; they change with the order, CRY-1911): changer (0, -2, 0, -2), T = -4,
m^2 = 8; places m^2 = 432, 238, 184; proton roots 238, 188, 108, 70, 4 by slot; neutron roots 142, 108, 44, 22, -12.
m^2(changer)/m^2(proton root) = 4/119, 2/47, 2/27, 4/35, 2 by slot: square roots 0.18, 0.21, 0.27, 0.34, 1.4. A
Cartan direction has the zero frame. Textbook FROM MEMORY (the repo's PDG files, `sims/run1833/pdg/`, hold only S004
and S035, the muon and the tau; no pion): m_pi+ = 139.570, m_pi0 = 134.977, m_p = 938.272 MeV, so 0.1488 and 0.9671.
**No canonical number falls out**: the ratio depends on the slot, none is 0.149, and pi0 (weight 0) against pi+
(m^2 = 8) gives no 0.967. Reported, not pursued.

## READING (kept apart)
- 'Pion exchange deconstructed is our 32 joining roots' holds in this form only: the 32 are exactly the hand-keeping
  quark-antiquark sums. By the textbook's charges only +-c of them is a pion (pi+-), and pi0 is c's Cartan direction;
  the 20 movers are isoscalar and change the ring place (K0's shape if places are generations; in the nucleus picture
  the change of slot); the 10 places have Y = +-1 (A = +-2: the charges of p + n = h, a deuteron's, not a meson's).
  The textbook's pion as a field (pseudoscalar, hand-flipping) has the charges of the 40 doublet roots: the nucleon
  roots themselves are 'q qbar' by charges, with baryon number 0. This is CRY-1885's disagreement of names again
  (the nucleus picture's nucleon is the particle picture's lepton or Higgs-type doublet), now seen from the quarks.
- Our picture of the photon, made exact: the photon is not one of the 240 roots; it is one of the eight directions
  E8 carries at weight 0, and on the stack those eight ride each level (the imaginary roots m delta, each eightfold).
  It is produced by the bracket of a root on one level with its opposite on another: 'where two meet'. A mover is a
  root: it acts as an edge itself (CRY-1927); an electron root is no edge between nucleon roots, and what it gives on
  meeting its opposite has 3/8 along Q. That is the gap, in the algebra: roots act directly, weight-0 directions only
  through a meeting.
- The 'neutrino's photon': four directions P_k, at right angles to Q, read the slot. A gamma read as 'h_m on delta'
  would be neutral to charge: it is not the textbook's photon. The textbook has no such massless carrier (a gauged
  family symmetry would have them); kept as a lead, not a result.
- Does (d) repair run 2172? In part: something null on one link with Q's label exists (Q on k delta). Not repaired:
  E12 cannot tell Q from the other seven; link 1 only is delta itself (the others by the turn); the level k is not
  tied to a day sum or to 2172's c = 4; and the mover as a root is still not light.

## Predictions: held and FAILED
Held: P1 (72 = 32 + 40 by hand; three Q = +1 candidates), P2 (pi0 = h_c; mover = two places; c + mover no root),
P3, P4, P5, P6 (the ten pairs are not opposites), P7 (no number). **FAILED**: the number of ways (I checked 9 for a
place and 9 for a doublet root: they are 12 and 15). Not predicted: d_R is named by a pair of places, so u_R(k) +
dbar_R gives the place that is the OTHER one of the pair; a mover arises in 18 ways of which 12 right-handed.
P8 (kaons, eta) was only a naming and stays one.

## Slips
- A leftover line computing an unused list in the quark loop, and a check with a stray 'or': removed, rerun.
- The first check of 'ways' asserted my wrong guess and failed; restated with the numbers found and the slip said.
- A string replacement failed once (a typo in the anchor); no file was changed by it.

## Limits
- Charges and sums of roots only. No spin, no parity: 'pseudoscalar' and 'vector' are not in a root; 'hand' is the
  label's (doublet against singlet). A sum of two roots is the bracket of two root vectors, not a bound state.
- T3 is weak isospin, on left-handed roots only; the textbook's strong isospin acts on both hands. This is why the
  right-handed step u -> d lands on a place.
- Jacobi with the central term on sampled triples; the affine bracket is the standard one, not derived from the tick.
  That 'meeting' in the adopted sense (QUA-096) IS the bracket is a reading.
- Standard order only; frames at E12 for it only. Five ring places: which is 'the first generation' is not given.
- No range, no potential, no mass: nothing about Yukawa's e^(-m r)/r. No hostile read.

## New relative to which record
CRY-1885 (dictionary: places, movers, nucleon roots, changer, X in the tick's labels; quarks 'appear with an added
place'): adds every colourless root as a quark-antiquark sum, the split 32 + 40 by hand, the rules by ring place, the
numbers of ways. CRY-1919 (Q in the plane of s5 and c; a mover is not light): adds the bracket that makes a Cartan
direction on a level, the share 3Q^2/8, the eight directions named, the movers' own four and what they read, delta as
one link. CRY-1927 (only 32 roots join nucleon roots): adds what the 32 are in quarks. CRY-1613, CRY-1631: a place for
the photon's label (weight 0, on delta), with the limit that E12 does not tell the eight apart.

Next computation: the level. Which k of 'h_a on k delta' a body can shed: tie m + m' to the day sums (a at level
-f(a) t, -a at +f(a) t) and to CRY-1705's c = 4, for a proton root against an electron root of the same slot.
