# Run 2343: is the Higgs a pair of chi of opposite hands?
## Asked
From a side discussion: the 40 roots with the Higgs doublet's labels (T3 = +-1/2, Y = +-1/2, no colour) are the lepton
doublets L and Lbar, and they join the Standard Model's three mass-term shapes (L L e^c, L Q d^c, Lbar Q u^c) as a
third root: two Higgs doublets, carried by roots that have a hand. Probe: does a pair (L, Lbar) of opposite hands make
something hand-less with the doublet's charges (by the icosian product of run 2341, or otherwise), and does it join the
same meetings? Then the old labels (frame B).
## Searched
registry 'Higgs', 'Higgs doublet', 'Higgs root', 'Yukawa', 'R-parity', 'lepton number', 'two Higgs doublets',
'Distler Garibaldi'. Found: CRY-1150 (Lean: 100 matter and 40 Higgs-type roots; the meetings a + b + h = 0 are exactly
120 (Q, u^c, Lbar), 180 (Q, d^c, L), 60 (e^c, L, L, either L as h), with the place rule): the side discussion's counts
are in Lean already. CRY-1053 (Higgs directions on the four copies are quaternion units, up- and down-type in opposite
classes). CRY-1168 (the mass ladder built on these roots). H-002 (Distler and Garibaldi: inside E8 a root cannot be told
scalar or fermion; the framework puts Lorentz outside E8, CRY-633).
## Argued before computing (frame A)
The hand is minus the sign of the Z5 grade g = 2 sum(w) mod 5 of the SU(5) weight w; for a colour singlet,
sum(w) = 5a + 2Y, so g = 4Y mod 5: the hand of a colourless state is a function of its hypercharge. Y = -1/2 forces
g = -2 (hand +1), Y = +1/2 forces g = +2 (hand -1). The grade adds under sums, so no combination of roots, pair or
otherwise, is hand-less with the doublet's charges; an opposite-hand pair has grade in {-1, 0, 1} and never sums to a
Higgs-type root (grade +-2), while two same-hand roots of grade -1 do (that is the meeting itself: h = -(a + b)).
## Predicted
H1. Exact: g = 4Y mod 5 on every colourless root and lattice vector; no opposite-hand pair of roots sums to one of the
    40; the 40 are sums of two same-hand roots (the meetings of CRY-1150).
H2. The icosian product (not additive) of an L and an Lbar is again a root (norms multiply: a unit times anything of
    norm 1 or 1/phi^2 has norm 1 or 1/phi^2) or a lattice vector of norm 1/phi^4; whatever it is, its charges fix its
    hand by H1, so no product is a hand-less doublet. Guess for the products' kinds: mostly non-matter (gluon, W, X,
    ring) and matter with no pattern.
H3. Frame B (old labels: so(10) x su(4), 248 = (45,1) + (1,15) + (10,6) + (16,4) + (16b,4b)): the Higgs-shaped roots
    sit in the (10,6), outside the sixteens, so they have no hand there; they are sums of two same-hand matter roots
    from different copies (16 x 16 contains 10, 4 x 4 contains 6), giving the shapes u^c Q H, d^c Q H, e^c L H.
    Prediction: the side discussion's reading 1 holds in frame B and fails in frame A, and in neither is the Higgs a
    pair of OPPOSITE hands: a mass term pairs two left-handed (same-hand) Weyl fields into a scalar.
## Results (out.txt; exact: integer roots, rational charges)
- H1 HELD: g = 2(2Y) mod 5 (that is 4Y) on all 275 colourless vectors tried (roots and 20000 random lattice
  vectors); no pair of opposite hands sums to one of the 40; the 40 are exactly minus the sums of two same-hand roots,
  in the shapes (ordered pairs) Q u^c Lbar 240, Q d^c L 360, L e^c L 120 and their conjugates (CRY-1150's 120, 180, 60).
- H2 HELD: of the 800 icosian products of an L and an Lbar (both orders), 600 are roots of every kind (Q 140, Qbar 68,
  d 64, u^c 62, d^c 52, ring 48, L 44, Lbar 32, X 26, u 20, gluon 14, e^c 14, W 8, e 8) and 200 are lattice vectors of
  norm 5 - 3 phi = 1/phi^4, spread evenly over the five grades; none is hand-less with the doublet's charges, as H1
  forces. Sums L + Lbar: 120 ring roots, 20 W, 20 zero, 240 not roots.
- H3 HELD, and more: in the old labels the 24 Higgs-shaped roots (12 neutral, 12 charged) all lie in the (10,6), hand
  0. No opposite-hand pair sums to one. As minus the sum of two same-hand matter roots they meet exactly the shapes
  u u^c, d d^c, e e^c, nu nu^c (the four Dirac mass terms) and d u^c, u d^c, e nu^c, nu e^c (the charged partner of the
  doublet): 144 per quark shape (three colours), 48 per lepton shape, 768 in all, every one joining TWO DIFFERENT copies;
  none of the lepton-number or proton-decay shapes.
## What this says
The reading 'the Higgs is a pair of chi of opposite hands' fails in both frames, exactly: an opposite-hand pair never
sums to a Higgs-type root, and in frame A no combination whatever is hand-less with the doublet's charges, since there
the hand is the hypercharge mod 5. What does make the hand-less scalar is a pair of the SAME hand, as in a Dirac mass
term built from two left-handed fields: the Higgs-type root is minus the sum of the two matter roots it joins.
The frames differ where it matters: in frame A the joining roots are the lepton doublets themselves (lepton number
broken, the shapes of R-parity violation present), in frame B they are hand-less roots of the (10,6), the
Higgs of so(10) (16 x 16 x 10), with only the Standard Model's mass shapes plus the neutrino's Dirac mass. This counts
for frame B in the open question of the two readings of the labels. The price in frame B: one Higgs root always joins
two different copies (the 6 of su(4) is antisymmetric), so a single root gives no mass on the diagonal of the copies
(compare CRY-1114, CRY-1150's note on antisymmetry).
## Limits
Root sums only, no bracket signs; which copies are the families is not settled here. Frame B is read from the old
scripts (the archived scripts of the old labels, read only, same coordinates); it is not in the package.
Ported 13 Dec: the logic now lives in physics.particles (tests in tests/test_higgs.py: frame A, H1 and the H2 icosian products). Frame B used the retired old labels and is not reproducible in the package.
