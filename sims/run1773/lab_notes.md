# Run 1773: which charges does a left-right pairing of the sixteen keep? (the bridge sixteen <-> walk)

## Searched first
`registry.py find` / `seen.py` with: "hypercharge sixteen", "electric charge mass pairing", "left right hands sixteen",
"Higgs", "weak isospin hand" (the first, second, third and fifth give 0 records; "Higgs" gives 69 old-map and
CRY records, none that pairs the sixteen's left with its right by a root). Read: CRY-013, CRY-625, CRY-808,
CRY-812/773, CRY-819, CRY-785, CRY-760, CRY-150; Lean headers Physics/Particles/Sixteen (mass pairing `massPair`:
the product of four orthogonal mirrors, flips plus set by {0,1,2,3}, negates q3), Physics/E8/Hub (`Ys`, `T3s`,
`Qs`, `hyper_unique`), GaugeAnomaliesAndChirality (Pati-Salam in D5), DiracOnThePair (K, Gamma_a),
Physics/SpaceTime/PauliWithOneHand (second factor R_a); ATLAS row "A hand: not located; the left-handed convention is put in".

What is already there and what is not:
* Sixteen.lean already has the pairing of the sixteen with charge nought (`unique_flip`, `massPair`), with
  the charge on the five slots put in (w5). It does not say which OTHER charges it keeps, does not use Y or T3,
  and has no walk. CRY-760 and CRY-773 say outright: nothing joins the walk's pair to the sixteen's q3.
* No definition of "the hand" of a state of the sixteen exists on the map (ATLAS: "not located"). The convention is
  CRY-013/205: the sixteen (Up) is ALL left-handed Weyl fields; the right-handed ones are the conjugates (Down).

## Conventions used here (stated before computing)
* Five slots, x_a = sg_a/2 = +-1/2 (Sixteen.sg). A linear charge is q_w(v) = sum_a w_a x_a(v), w in Q^5.
  Tower charges: Y = -(1/3)(x0+x1+x2) + (1/2)(x3+x4)... in the tower's normalisation Q = T3 + Y (Hub: Ys, T3s, Qs).
  (The task's guide "Y = +-1" is the other normalisation Q = T3 + Y/2; here the Higgs's Y is +-1/2.)
* Hand, two readings, BOTH computed:
  (C1) CRY-013 convention: Up = left, Down = their conjugates = right. A "right partner" of v in Up is -w, w in Up.
  (C2) Pati-Salam reading inside the same five slots: SO(4) on slots 3,4: T3L = (x3-x4)/2, T3R = (x3+x4)/2. A state
       is a weak doublet (left) when x3 x4 < 0, and a doublet of SU(2)_R (right) when x3 x4 > 0.
  The mass term v w h is a bilinear of two left fields; the right-handed state is the conjugate of w.

## Predictions (written BEFORE computing)
P1. The sixteen with the tower's w5, Ys, T3s reproduces one standard generation: Q_L(3x2), u^c, d^c, L, e^c, nu^c.
P2. The pairing that already exists, massPair (flip slots {0,1,2,3}, keep slot 4), pairs u_L with u^c, d_L with d^c,
    e_L with e^c, nu_L with nu^c, same colour. It flips C2's hand. (By hand, from the sign pattern.)
P3. Inside one sixteen there is NO single E8 root r with v + r = (right partner): v + w is not a root (CRY-013
    `up_sum_not_root`). The Higgs is then not a root of the same copy; as a weight it is x_v + x_w = +-e_4 (the
    D5 vector weight on slot 4), with colour 0, Q = 0, T3 = -+1/2, Y = +-1/2 (tower normalisation).
    Between different copies (families), a root of the (10,6) may do the job: to be counted.
P4. Kept charges: those with w_4 = 0. In CRY-808's traceless form: exactly span{colour(2), Q}: 3 dims. With the
    non-traceless x-form I expect ONE more: B-L (a Dirac mass keeps B-L). Y and T3L, T3R are NOT kept.
    (If the kept charge is not Q, that is a failure; I do not expect it.)
P5. Uniqueness: given colour-opposite pairs only, several partners exist for a left state. Requiring the Higgs weight
    to be colour-blind AND electrically neutral cuts them down to one orbit of Higgs weight (+-e_4 for the pair
    (v, massPair v)); up-type and down-type use OPPOSITE signs (H and H^c); nu^c gets a partner.
    Count: 8 orbits {v, Pv} = 8 Dirac fermions (3 u, 3 d, e, nu).
P6. The walk join: with K on the walk and P on the label, with the right hand's label read as the conjugate
    (charge operator Z (x) D), the tick splits into 8 independent copies of the plain pair walk, one for each
    orbit {v, Pv}; the diagonal label charges that commute are exactly D(Pv) = -D(v), 8 dims, containing
    the three/four linear ones of P4. With the naive charge D (x) 1 (no conjugation) NONE of the linear charges
    commutes (that is CRY-773 again). So the identification "walk hand = label hand" and "right label =
    conjugate" are two put-ins; the first is forced by closure (K flips Z and P flips the label hand), the
    second is CRY-013's convention.
P7. Weak SU(2): the weak generators act on the label alone and do NOT commute with P (T3 has w_4 != 0). The walk's
    second factor R_a is a doublet on all 16 numbers (4 doublets per hand), the weak SU(2) on the label is 4
    doublets on the left 8 and nothing on the right 8: counts match per hand (4 and 4), with SU(2)_R on the right in
    reading C2, but the tick does not keep R_a (CRY-819: only at cos m = 0), so weak isospin cannot be the walk's
    second two as a kept charge. Expected: not an identification, only a count.

## Results (scripts: a.py to h.py, sixlib.py; python: .venv/bin/python from the repo root; walk matrices from sims/run1769/pairlib.py)
Marks: [exact] = integer/rational enumeration over the 240 roots; [hand] = short algebra written out here;
[numeric] = 256 x 256 floating point, zeros are exact 0.0, nonzero norms are of order 0.3 to 1.

### A. The sixteen with the tower's labels [exact, a.py]
Slots x_a = sg_a/2 = +-1/2; Q = T3 + Y; the x-forms equal the tower's whole-number plus-set forms Y6, T2, Q3 on all 16 (checked).
Hand (reading C2): T3L = (x3 - x4)/2, T3R = (x3 + x4)/2; left (weak doublet) iff x3 x4 < 0, right (SU(2)_R doublet) iff x3 x4 > 0.
| kind | count | plus set | Q | Y | T3L | T3R | B-L | C2 hand |
|---|---|---|---|---|---|---|---|---|
| u_L | 3 | {i,3} | 2/3 | 1/6 | +1/2 | 0 | 1/3 | L |
| d_L | 3 | {i,4} | -1/3 | 1/6 | -1/2 | 0 | 1/3 | L |
| nu_L | 1 | {0,1,2,3} | 0 | -1/2 | +1/2 | 0 | -1 | L |
| e_L | 1 | {0,1,2,4} | -1 | -1/2 | -1/2 | 0 | -1 | L |
| u^c | 3 | {j,k} | -2/3 | -2/3 | 0 | -1/2 | -1/3 | R (conj of u_R) |
| d^c | 3 | {0,1,2,3,4} minus colour i | 1/3 | 1/3 | 0 | +1/2 | -1/3 | R |
| e^c | 1 | {3,4} | 1 | 1 | 0 | +1/2 | 1 | R |
| nu^c | 1 | {} | 0 | 0 | 0 | -1/2 | 1 | R |
Target (one standard generation) reproduced: Q_L 3x2, u^c, d^c, L, e^c, nu^c; 8 weak doublet states and 8 SU(2)_R doublet states (Pati-Salam (4,2,1)+(4bar,1,2)).
Not in the tower: a definition of the hand (ATLAS: "not located"). Under CRY-013 (C1) all 16 are left fields and the right ones are the conjugates (Down); C1 cannot tell
a Dirac pair from a Majorana one (nu_L with conj(nu_L)). C2 is a reading, but made of the tower's own slots 3,4 (the weak pair at the hub).

### B. Pairings left <-> right [exact, b.py c.py d.py e.py f.py]
Mass term v w h (two left fields and a Higgs weight h with x_v + x_w + h = 0); the right partner of v is the conjugate of w.
1. The pairing the tower already has, massPair (flip plus set on {0,1,2,3}, i.e. x -> (-x0,-x1,-x2,-x3,x4)): partners u_L<->u^c, d_L<->d^c, e_L<->e^c, nu_L<->nu^c with the SAME colour,
   flips the C2 hand on all 16. Higgs weight: x_v + x_w = (0,0,0,0, +-1) = +-e_4, so h = -+e_4, for ALL 16:
   h_up (u, nu): colour 0, Q = 0, Y = +1/2, T3L = -1/2, T3R = +1/2, B-L = 0;   h_down (d, e): Q = 0, Y = -1/2, T3L = +1/2, T3R = -1/2, B-L = 0.
   (Tower normalisation Q = T3 + Y; in Q = T3 + Y/2 these are Y = +-1.) They are the two neutral members of the bidoublet (1,2,2) = the weights +-e_3, +-e_4 of the 10 (e_3: Q = +-1).
2. Root steps: inside the sixteen v + w is never a root (0 of 256 ordered pairs) and the 160 root steps v -> w in Up are the D5 gauge roots; none has the same colour and the other C2 hand
   (0). So there is NO single root that takes a left state to its right partner inside one sixteen: the Higgs is a weight (x_v + x_w = +-e_4, norm 4 in E8's form), not a root there.
   Between copies of the sixteen (E8 = D5 x A3: roots by (D5 type, coefficients on nodes 6,7,8)): the 60 vector roots (the 10 with the 6; D5 weight +-e_a) take v in Up (1,0,0) to the copies
   (-1,-1,-1), (-1,-1,0) (mirrors of copies (1,1,1), (1,1,0)) and (3,2,1), 80 steps each. Colourless ones (+-e_3, +-e_4): for every v exactly ONE neutral root (x = +e_4 for u_L, u^c, nu_L, nu^c; x = -e_4 for d_L, d^c, e_L, e^c)
   to each of the three copies, and the target u = v + r is the conjugate of the massPair partner of v (checked on labels, all 16 x 3). The charged ones (+-e_3) give the Q-changing pairs (u_L-d^c, nu^c-e_L, ...).
3. Every pair of Up x Up with colour(v) + colour(w) = 0: 40 ordered pairs; by Higgs weight (Q, Y, T3L, T3R, B-L) classes of sizes 8 (Q=0,Y=+1/2), 8 (Q=0,Y=-1/2), 8 (Q=+1), 8 (Q=-1),
   and the same-hand Majorana types nu_L nu_L (Y=1), nu^c nu^c (T3R=1), e^c e^c, e_L e_L, e_L nu_L, e^c nu^c. The 16 ordered pairs with h = +-e_4 are exactly the massPair ones.
4. Weyl group of D5 as maps Up -> Up (1920 elements) [exact]: only 4 give colour(gv) = -colour(v) for all v: flips {0,1,2,3} (neutral h, = massPair, keeps Q), flips {0,1,2,4} (charged h, u_L<->d^c, e_L<->nu^c, keeps colour not Q),
   and the two with the swap 3<->4 (non-involutive: mixtures). All four flip the C2 hand. Single reflections in the 240 roots: none is a colour-opposite pairing of the 16 (images in Up for
   5 to 16 of the 16 states, colour-opposite in none). The tower's storey turns T1..T5 (product of node mirrors) map Up to Up but colour-opposite for 4 of 16 only; T6 to T8 do not keep Up. So the
   operation that does the pairing is the Weyl element of storey 5 already in Sixteen (massPair), not a root step in one sixteen and not a storey turn.
5. Kept charges [exact: kernel of {w : w.x(v) + w.x(Pv) = 0 for all v} (right label read as the conjugate); hand: the sum is 2 w_4 x_4(v)]:
   $$ q_w(v) + q_w(Pv) = \sum_{a=0}^{3} w_a (x_a - x_a) + 2 w_4 x_4 = 2 w_4 x_4(v), $$ so the kept charges are exactly $w_4 = 0$, i.e. $w \perp h$, the orthogonal complement of the Higgs weight in the five-slot Cartan.
   Dimension 4 in the x-form (w in Q^5): colour H3, H8, electric charge Q, B-L (equivalently T3V = T3L + T3R = Q - (B-L)/2). Y, T3L, T3R are NOT kept; in CRY-808's traceless form (sum w = 0) the kept space is 3 dimensional:
   span{H3, H8, Q}. Naive reading (right label NOT conjugated, charge D (x) 1): q_w(v) = q_w(Pv) gives w_0..w_3 = 0: only x_4 = T3R - T3L is kept, Q is not (this is CRY-773 again, plus one: the Higgs's own charge).

### C. Uniqueness [exact, e.py]
* Bijections P of the sixteen with colour opposite and Q kept (conjugate reading): exactly 2 (massPair, and the one that leaves nu_L, nu^c each paired with itself: a Majorana-type pairing). With the C2 hand flip required: exactly 1 = massPair.
  Per kind the partner is forced: u_L(i) -> u^c(i) only (d^c(i) has the wrong Q), d_L(i) -> d^c(i), e_L -> e^c, nu_L -> nu^c (or nu_L itself, same hand).
* Colour opposite plus hand flip, no condition on Q: 256 bijections (so Q is what fixes it; colour alone does not). The charged bidoublet pair (flips {0,1,2,4}) is the other D5 element.
* Up-type and down-type do need different Higgs weights, +e_4 and -e_4 (H and its conjugate), as in the standard model; one root cannot serve both, but the two are negatives of each other (the weights of one 10).
  The right neutrino has a partner (nu^c <-> nu_L with +e_4, like u). Count: 8 orbits {v, Pv} = 8 Dirac fermions (3 u, 3 d, e, nu), 16 states.

### D. Join with the walk [numeric, g.py h.py; the identities by hand]
Model: walk 16 real numbers (sims/run1769 pairlib: U, K, Z) tensor the 16 labels; tick $W = (\cos m - \sin m\, K\otimes P)(U \otimes 1)$; $(K\otimes P)^2 = -1$ because $K^2 = -1$, $P^2 = 1$.
Put in: (i) P = massPair as a permutation matrix (a real label table); (ii) the walk's hand Z is identified with the label's hand $\chi$ (C2): the sector $Z\otimes\chi = +1$ (128 dim) is invariant because K flips Z and
P flips $\chi$ [checked: S invariant under all 8 coefficient matrices]; (iii) the charge of the right-hand component is the conjugate: $Q_{phys} = Z\otimes D$.
* By hand, exact: $[Z\otimes D, W]=0$ iff $DP = -PD$ (using $ZK=-KZ$, $[Z,U]=0$); the sector decomposes into 8 independent copies of the plain pair walk, one per orbit {v, Pv}: with $\Phi$: (walk i<8, v) and (walk i>=8, Pv) the block is $\Phi W_{plain}\Phi^T$. Check [numeric]: two orbits (4 labels, 32 dim): commutant dimension 4 = $M_2(\mathbb R)$ at generic m (cos 4/5, cos 5/13), 32 at cos m = 0 (the $H+H$ of CRY-819 per orbit, times $M_2$). For 8 orbits that is 64 (generic) and 512 at cos m = 0 (not run, from the block structure).
* Diagonal label charges that commute with the tick [numeric, zeros exact]: conjugate reading: 8 dim (= {D : D(Pv) = -D(v)}, one number per Dirac fermion) at generic m and at cos m = 0; 16 at m = 0 (no meeting, nothing paired). Of the linear ones: Q, B-L, T3V, colour H3, H8 commute (norm 0); Y, T3L, T3R, x_4 do not (norm 0.3 / 0.3 / 0.3 / 0.6 at m with cos = 4/5).
  Naive reading: also 8 dim; of the linear ones only x_4 commutes. The same 8, 8 and 8 hold in the sector $Z\chi=-1$ and on the full 256: the identification (ii) is not needed for the kept charges; it only decides which walk hand carries the weak doublet.
* Non-abelian [numeric]: weak T_a (left only) and T_a (right only) do not commute (norm 0.30 at cos 4/5, 0.5 at cos 0, 0.46 at cos 5/13), nor do $T_a^L + T_a^R$ for a = x, y; but $T_z^L + T_z^R$, $T_x^L - T_x^R$, $T_y^L - T_y^R$ DO (norm 0 at all three masses): a diagonal SU(2) (it closes: $[X_x,X_y] = i(T_z^L + T_z^R)$, etc.) is kept, the custodial group in the conjugate-twisted basis; inside the six-dimensional span the kept space is exactly 3 dimensional. $P T_z^L P = -T_z^R$.
* Weak isospin vs the walk's second two: counts agree per hand (the 8 numbers of a hand are 4 doublets of $R_a$; the 8 left labels are 4 weak doublets; the 8 right labels are 4 SU(2)_R doublets): equal representation content, which is why the picture "weak = left second two, SU(2)_R = right second two" is not excluded. But [numeric, plain walk] $R_x$ on the left hand only, on the right hand only, on both, and the spin $L_x$ all fail to commute with the tick (0.6, 1.2, 1.2, 1.2 at cos 4/5; 1.0 at cos m = 0), and CRY-773/812 say nothing but scalars commute for generic m. So the weak SU(2) cannot be identified with the walk's second two as a KEPT charge; nothing forces the identification beyond counting.

## Predictions vs results
P1 yes. P2 yes. P3 yes (no root inside one sixteen; Higgs weight +-e_4; roots exist between copies, 3 copies, one neutral root per v each). The guide's Y = +-1 is the other normalisation (here +-1/2): not a failure.
P4 yes in the traceless form (span{H3,H8,Q}); in the x-form one more, B-L, as predicted. P5 yes, with a nuance: colour plus Q fixes P; colour plus hand flip alone leaves 256.
P6 yes, with ONE FAILED sub-prediction: the naive (no conjugation) reading keeps NOT nothing but exactly one linear charge, x_4 = T3R - T3L (the Higgs's own direction).
P7 partly failed: I expected only a count. The tick DOES keep a diagonal SU(2) built from T^L and T^R (custodial), 3 generators, at every mass tested.
Slips: first g.py was killed (full SVD of a 524288 x 16 matrix); a module name clash lib/lib; fixed. The sign choices in the su(2) generators (a cocycle gauge) decide which of L+R and L-R is kept for x, y: the statement is "a diagonal SU(2) up to an automorphism of SU(2)_R", not a basis-free identification; SU(3)_c beyond its Cartan was not tested.

## Limits
Hand C2 is a reading from slots 3,4 (the product $\mathrm{sg}_3\mathrm{sg}_4$), not on the map. P is the existing massPair: a Weyl element, unique here by colour + Q + hand flip, not derived from the walk. One generation, one mass angle m for all 8 Dirac fermions (so no mass hierarchy: the tick has one m). The kept charges are linear, momentum independent; a momentum-dependent charge or a second pair is not covered. The Higgs sits only as a weight; no vev, no dynamics, no scalar field.
