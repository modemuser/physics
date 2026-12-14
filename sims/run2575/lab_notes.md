# Run 2575: composites on the holon's sides (the proton, the hadrons, and what X, W and the gluon are made of)

Exploring (a guess is a guide and is said to be one). Code: `physics.particles.composites`, test
`physics/tests/particles/test_composites.py`.

## Searched first

`registry.py find proton quarks sides` (0 records), `find hadron mass` (CRY-354, open: alpha_G waits for the hadron
mass), `find gluon sides` (0), `find nucleon mass` (CRY-NEW-291, CRY-NEW-294, CRY-NEW-298, CRY-2019), `find sides
additive` (0), `find pair_mediant` (CRY-NEW-406), `seen.py proton sides` (CRY-NEW-254, -257, -295, -342, -343).
What stands and is not repeated:

- CRY-NEW-384 (run 2570): every root of a kind has one pair of sides (E_e, E_o) up to exchange; u, alpha omega =
  (1 - u^2)/4, m = 2 sqrt(E_e E_o) by kind; the leptons' Koide angle 2/9 is the X roots' (u = 1/3).
- CRY-NEW-294, -295, -257: the nuclei line takes a nucleon as ONE root at sides (6, 9) (proton) or (9, 6)
  (neutron), sums the sides of A nucleons componentwise (B = 15 A, u = (N - Z)/(5A)), and owes m_n - m_p and
  m_p/m_e (the bare holon gives m_n = m_p).
- CRY-NEW-406: mediant shares for a pair (sides summed), a choice of the layers sheet.
- CRY-NEW-291: hadrons.baryon builds colourless three-quark baryons with charges 1 and 0 (no masses).

New here: (1) whether the sides add on root sums (alpha + beta = gamma, all three roots), i.e. whether summing sides
is the structure's own rule or a choice; (2) every bracket of two kinds that gives X, W, gluon (and every other
kind), with the sides on both ends; (3) the hadrons as sets of quark roots (hadrons.baryon / meson), with and without
gluons, on two rules of composition (sides summed; sides of the summed root), compared with the PDG's ratios.

## Predictions (written before any number of this run was computed)

1. The sides are a quadratic form of the root: the day's bit at tick t is g_t(a) = <row, W^t a>, linear in a, and
   E_e = sum over even t of g_t^2. So sides(alpha + beta) = sides(alpha) + sides(beta) + 2 (B_e, B_o)(alpha, beta),
   with a cross term. Predicted: the cross term is not zero on most root triples, so summing sides is NOT the
   structure's rule in general (Q (E = 19) and L (15) do not sum to X (15)); it holds at most on a minority of
   triples. Summing the parts' sides (the nuclei line's rule) is then a choice.
2. Vertices: the gluon is Q + Qbar (two colours, one isospin) and u + u^c, d + d^c; W is Q + Qbar (one colour, two
   isospins) and L + Lbar; X is a quark plus a lepton (leptoquark) or two quarks (diquark), never two leptons.
3. Additive sides (the nuclei line's rule) on three Q roots: E = 57, sides (29, 28) or (30, 27) up to exchange, so
   p, n, Delta, Lambda share two possible masses; m_Delta/m_p = 1 (miss: measured 1.31), m_n - m_p is 0 or of
   either sign by orientation, not forced. Mesons q qbar: E = 38, u = 0 or 1/19; m_pi/m_p near 2/3 (miss: 0.149);
   pi and rho (omega) degenerate (miss).
4. Sides of the summed root (the alternative rule): pi0 of u ubar of one colour sums to zero and is massless; pi+
   (u dbar, one colour) sums to a W root (15, 15). This rule separates flavours; whether it puts Delta above p is
   not predicted.
5. Three gluons added (the owner's "1.5 doublets plus 3 gluons", as stated): under summed sides they add (30, 30)
   to every baryon alike: ratios move toward 1, Delta/p stays 1.
6. No composite under summed sides lands on |u| = 1/3 or 1/5 (the quark sides are nearly balanced: u <= 1/19 for
   three quarks).

## Results (computed, `physics.particles.composites`; every number below is asserted in the test)

### 1. The rule of composition

The sides are quadratic forms of the root, built on the eight basis vectors (`forms()`), and they give the sides of
all 240 roots (`form_reproduces_sides`). With E = E_e + E_o and D = E_e - E_o,

    m^2 = 4 E_e E_o = E^2 - D^2,

E an energy, D a momentum, u = D/E. Against E8's own metric E has eigenvalues 1, 6, 10, 15 on invariant spaces of
dimension 1, 4, 2, 1 (trace 60: the mean E of a root is 15); D has rank 2. Being quadratic, sides(-a) = sides(a): a
root and its conjugate have the same sides (the sides do not tell a particle from its antiparticle).

On a sum, sides(a + b) = sides(a) + sides(b) - defect(a, b), defect = -2 (B_e(a, b), B_o(a, b)). Over all 6720 root
sums alpha + beta = gamma:

| | count |
|---|---|
| sides add exactly | 46 (W = L + Lbar: 20; W = X + X: 6; ring = e + e^c: 20) |
| add with one part's sides exchanged | 0 more |
| energy of the defect >= 0 (fusing releases energy) | 6720, all |
| defect >= 0 on both sides | 6660; the 60 others are Q = X + e^c and Qbar = X + e, defect (4, -2) or (-2, 4) |

So: summing the parts' sides (the nuclei line's rule, CRY-NEW-295) is NOT the structure's rule for a fused body; it
is the invariant mass of free parts (the four-momenta (E, D) added). The structure's own rule for parts fused into one
vector is the sides of the summed vector, and on every root sum it lies below the parts in energy: a binding, a mass
defect, never an anti-binding. Two rules are therefore carried below: "parts" (free) and "whole" (fused).

### 2. What X, W and the gluon are made of (`made_of`, defect in brackets, both orientations)

    X     = Q + e (8, 2) | L + d (8, 6) | Q + u (10, 6) | Qbar + e^c | Lbar + d^c | Qbar + u^c | W + X | gluon + X
    W     = L + Lbar (0, 0) | X + X (0, 0) | Q + Qbar (4, 4)
    gluon = Q + Qbar (10, 8) | u + u^c (2, 2) | d + d^c (4, 4) | X + X (10, 0) | gluon + gluon (10, 10)

X is a quark with a lepton (Q + e: doublet quark and right-handed electron; L + d: lepton doublet and right-handed
down) or two quarks (Q + u), never two leptons. The W is two lepton doublets, or two X, with no binding at all, and a
quark pair with a binding of (4, 4): on the sides the W's lepton pair is free (W -> l nu) and its quark pair bound.
Two X of one orientation fuse into a gluon with the whole defect on one side, (10, 0).

E(X) = E(L) = 15 and E(W) = 2 E(L): the X and the lepton doublet sit on one energy and differ in momentum only
(|D| = 5 against 3), m_X = 10 sqrt2 against m_L = 6 sqrt6.

The leptons' angle (run 2570's lead), `pair_u`: an electron's two hands summed as one vector, e_L (the charge -1 root
of L) + e_R (the root e), charge -2:

| pair | <a, b> | share a ring place | \|u\| | count |
|---|---|---|---|---|
| L + e, charge -2 | 1 | no | 1/3 (X's u, angle 2/9) | 30 |
| L + e, charge -2 | 0 | yes | 3/5 | 20 |
| L + e^c (the mass term's own pair, charge 0) | -1 / 0 | no / yes | 1/5 / 1/9 | 60 / 40 |

So the two hands of the electron, fused, sit on Koide's 2/9 when they stand on different ring places (different
families in the package's convention, which puts one family's L and e^c on a shared place); on a shared place, at
3/5. A lead, not a law: it ties Koide's angle to a pairing ACROSS families, which is what a three-family relation
would need. Of the quark pairs, Q + u reaches 1/3 only where the sum is an X root.

### 3. The hadrons

Built by hadrons.baryon / hadrons.meson (colourless, Pauli checked); u and d at one ring place, s the d of another.
The whole rule's table is the same for every choice of the two places (20 choices). Three gluons of a colour cycle sum
to the zero vector: under the whole rule the owner's three gluons add nothing; under the parts rule they add (30, 30).

In the quark doublet D = -2 T3 (up (9, 10), down (10, 9)); on Qbar D = +2 T3. A doublet (u, d) of one colour is
(19, 19), balanced. Parts on left quarks therefore gives, for any set of n quarks,

    E = 19 n,  D = -2 T3,  m^2 = (19 n)^2 - (2 T3)^2,

and the proton is literally 1.5 doublets, (28.5, 28.5), shifted by its isospin: (28, 29), u = -1/57.

Mass ratios to the proton (model vs PDG, rel = model/PDG - 1):

| hadron | PDG / p | parts, left | parts, left + gluons | parts, right | parts, dirac | whole, left |
|---|---|---|---|---|---|---|
| Delta++ (uuu) | 1.313 | 0.999 (-0.24) | 1.000 (-0.24) | 0.947 (-0.28) | 0.978 (-0.26) | 2.173 (+0.66) |
| Lambda (uds) | 1.189 | 1.000 (-0.16) | 1.000 (-0.16) | 1.053 (-0.12) | 1.021 (-0.14) | 0.527 (-0.56) |
| Sigma+ (uus) | 1.268 | 1.000 (-0.21) | 1.000 (-0.21) | 1.000 (-0.21) | 1.000 (-0.21) | 0.527 (-0.58) |
| Xi0 (uss) | 1.401 | 1.000 (-0.29) | 1.000 (-0.29) | 1.053 (-0.25) | 1.021 (-0.27) | 0.527 (-0.62) |
| Omega- (sss) | 1.782 | 0.999 (-0.44) | 1.000 (-0.44) | 1.105 (-0.38) | 1.042 (-0.42) | 2.173 (+0.22) |
| pi+ (u dbar) | 0.149 | 0.667 (+3.48) | 0.496 (+2.33) | 0.684 (+3.60) | 0.674 (+3.53) | 0.589 (+2.96) |
| K+ (u sbar) | 0.526 | 0.667 (+0.27) | 0.496 (-0.058) | 0.684 (+0.30) | 0.674 (+0.28) | 0.825 (+0.57) |
| omega (u ubar) | 0.834 | 0.666 (-0.20) | 0.495 (-0.41) | 0.632 (-0.24) | 0.652 (-0.22) | 0 (-1) |
| phi (s sbar) | 1.087 | 0.666 (-0.39) | 0.495 (-0.54) | 0.737 (-0.32) | 0.694 (-0.36) | 0 (-1) |

Signs of three splittings (m_a/m_b - 1, model vs PDG):

| | PDG | parts, left | + gluons | right | dirac | whole |
|---|---|---|---|---|---|---|
| n - p | +0.00138 | 0 (tie) | 0 (tie) | +0.0526 | +0.0211 | 0 (tie) |
| pi+ - pi0 | +0.0340 | +0.0014 | +0.0006 | +0.0833 | +0.0328 | +inf (pi0 massless) |
| K0 - K+ | +0.0080 | -0.0014 | -0.0006 | +0.0769 | +0.0308 | -0.714 |

Sides, u and angle per tick (alpha omega = (1 - u^2)/4) of the proton: parts left (28, 29), -1/57, 812/3249; with
three gluons (58, 59), -1/117; right (19, 19), 0, 1/4; dirac (47, 48), -1/95; whole (24, 27), -1/17, 72/289. Whole:
Lambda, Sigma+, Xi0 at |u| = 1/9 (angle 20/81), Delta++ and Omega- at 3/37, pi+ the W root (15, 15), K0 a ring root
(6, 6), K+ (21, 21), pi0, omega, phi the zero vector. Binding (parts minus whole): proton (4, 2), bound; Delta++
(-24, -30), heavier than its parts and heavier than p + pi+ on both sides (51 > 24 + 15, 60 > 27 + 15): it can fall to
them.

### The count

Five compositions x (9 ratios + 3 signs) = 60 comparisons. A ratio matches within 5 per cent (this run's choice,
written before the table was printed); a sign matches when the model splits the pair the measured way (a tie is a
miss). Ratios: 0 of 45 (closest: K+/p with the owner's three gluons, -5.8 per cent, just outside). Signs: 9 of 15
(chance 1/2 each for a split pair; 3 ties count as misses). Beside the count, not counted: dirac's pi+ - pi0 = +0.0328
against the measured +0.0340 (4 per cent), a single place in 15 sign entries, a guide.

None of the compositions is the structure's own rule for a bound hadron beyond the whole rule's fusion of the quark
roots; every match above is a guide.

### What the values say

- The composition rule. The sides add like four-momenta (E, D), so the parts rule is the invariant mass of free
  parts; the fused vector is always lighter in energy than its parts on every root sum (6720 of 6720). On the root
  lattice, fusing is binding. The only free fusions are W = L + Lbar, W = X + X and ring = e + e^c.
- What a quark doublet is. Its two members carry the sides (9, 10) and (10, 9): isospin is the sign of the momentum
  D = -2 T3, and the doublet pair is balanced (19, 19). A proton is 1.5 doublets plus its isospin, (28, 29), under
  the free rule; the owner's three gluons (as a colour cycle) are (30, 30) in the free rule and the zero vector in the
  fused rule: the gluons carry 60 of the proton's 117 in energy when counted as parts, and nothing as a vector.
- What the sides see: the kind (19 a left quark, 6 or 7 a right one), the isospin (D), and in the fused rule which
  quark pairs are gluon-linked (identical flavours in two colours differ by a gluon root: the inner product of the
  pair is 1, so uuu and sss are the heaviest fused baryons, norm 12 against the proton's 8). What they do not see:
  spin (Delta+ = uud is the proton's content and omega the pi0's: every rule on roots gives them one mass; spin is
  from above E8, CRY-NEW-385), and, in the parts rule, the family (s weighs as d). The strangeness and hyperfine
  splittings (Lambda/p 1.19, Delta/p 1.31) are not on E8's sides.
- The right-handed singlets d (7, 7) heavier than u (6, 6) give n heavier than p and K0 heavier than K+ (both signs
  right, as m_d > m_u), the splittings 20 to 40 times too large.
- The fused rule makes the flavour-diagonal mesons (pi0, omega, phi) the zero vector, massless, and the charged pion
  the W root: pi+ fused is a W (its decay goes through one). The pion's lightness against the proton is reached by
  no rule (best +233 per cent).
- No hadron lands on X's 1/3 or the lepton doublet's 1/5 under any rule; the proton's u is never zero except with
  right-handed quarks only. The X's angle is reached by the electron's two hands fused across families.

## Predictions against results

1. Not additive: right (46 of 6720). Not predicted: the defect's energy is >= 0 on all 6720 (binding everywhere).
2. Vertices: right (gluon = Q + Qbar, u + u^c, d + d^c; W = Q + Qbar, L + Lbar; X = quark + lepton or two quarks,
   never two leptons); not predicted: X + X into W and into the gluon, W + X and gluon + X into X.
3. Parts on left quarks: right in every point (E = 57, (28, 29), n = p, Delta = p up to 0.1 per cent, mesons at 2/3,
   pi and omega degenerate).
4. Whole: pi0 massless and pi+ the W root, right.
5. Three gluons add (30, 30) and move the ratios toward 1, right.
6. No composite on 1/3 or 1/5: right. Slip in the prediction's reason: "u <= 1/19 for three quarks" holds for the
   parts rule only; the whole rule puts the proton at 1/17, Lambda at 1/9, Delta at 3/37.

## Slips

- While exploring I first read the census key (gamma, alpha, beta) with the kinds in the wrong order (took "Q, Q,
  gluon" for a gluon made of two Q, when it is a Q made of a Q and a gluon); caught before any table was written.
- The first test said the defect is >= 0 on both sides on all 6720 root sums; the run gave 6660: on 60 (Q = X + e^c,
  Qbar = X + e) one side takes in 2. The test now states the energy (all 6720) and the 60 exceptions.
- The first test of X's decompositions missed gluon + X.

## Limits

- Masses are on the holon's sides in its own units; only ratios are compared, and no scale is set.
- The PDG table holds no rho(770) mass (only the rho0 - rho+- difference): the omega(782) stands as the vector meson.
  The Delta is compared at the PDG's mixed-charge Delta(1232) mass.
- Mesons with gluons take one gluon (one for each quark pair, a choice); the whole rule on right-handed or Dirac
  quarks is not computed (which d^c root a family takes depends on the convention k0; under the parts rule the
  singlet sides are one per kind, so the choice does not enter).
- The electron's two hands at 1/3 sit on different ring places; which pairing is a family's own depends on the
  package's family convention.

## For the coordinator

- `physics.particles.composites` reads `physics.particles.measured` and `quark_angle`; its side in `physics/sides.py`
  is "application" (test_sides lists it as a wrong-way read until it is registered).
- No put-in: the 5 per cent window is a numerics tolerance (`MATCH_TOL`); no config Setting is read or needed.
