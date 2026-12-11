# Run 1790: Renou's real-versus-complex functional on the tower's pairs (diamond H-012)

## Searched first

`scripts/registry.py find` and `scripts/seen.py`, with: real quantum theory; complex structure; Renou;
entanglement swapping; K squared minus one; rebits; Tsirelson; commuting i; two walkers pair; swap.

- No record holds Renou, real quantum theory, entanglement swapping or "K squared minus one". Renou is
  only in the diamond texts (`notes/HOLLOW-DIAMONDS.md` H-012, `notes/hollow-diamonds-foundations-matter-2026-12-01.md`
  item A3, `notes/diamonds-sweep-2026-12-02.md`: "Renou's functional ... not computed").
- The Bell instance: CRY-735, CRY-100, CRY-097 (Lean, `Physics/SpaceTime/BellOnThePair.lean`,
  `Reached/CheapRebases.lean`): REAL rebits on the eight links, $J = \mathrm{Rev}\,D_2(L_x,L_x)$,
  $Z = D_2(1,-1)$, analysers $A(a) = \cos 2a\,Z + \sin 2a\,JZ$, state $\psi=(e_0\otimes f_0+e_1\otimes f_1)/\sqrt2$
  put in (CRY-778), forced numerically by $J_z=0$ and parity (CRY-650). CRY-098 (no signalling):
  "for every real psi on two copies of the links": the pair space is the real tensor product $\mathbb R^8\otimes\mathbb R^8$.
- Where the i is: CRY-724 (run 1741): the mass law needs a real $K$ ($K^2=-1$, $KUK^{-1}=U^{-1}$, the hand swap,
  anticommutes with the helicity turns); Bell's $2\sqrt2$ needs no i; "what remains put in is the i of
  translations": $V(-k)\ne V(k)$, so the position-space field is complex, with i a central scalar
  (run 1741 lab notes, line 42 and 61). CRY-692: no real $J$ with $J^2=-1$ commutes with the tick (the coin's fixed
  line forbids it); the right turns $R_a$ commute with everything but the coin. CRY-722: the i as the root of the
  meeting, a lead. CRY-785: the second factor ($R_a$) and the put-in "both walkers carry the same value of the second
  factor", $(R_z\otimes R_z)\psi=-\psi$. CRY-812: no momentum-independent conserved $Q^2=-1$ for the massive pair.
- `seen.py` on "two walkers pair", "entanglement swapping", "K squared": nothing.

## What is tested and why

The walk's amplitudes and the Bell instance's operators are real. Renou et al. (2021) show that real quantum
theory, with independent sources composed by the REAL tensor product, cannot reach the value of their
network functional that complex quantum theory reaches and experiments see. So: does the tower compose two
independent sources like real QM (conflict with experiment) or like complex QM in real dress (one i shared
by all parties: no conflict)?

## Predictions (written before computing)

- P1 (A). The functional reconstructed from memory (below) gives $6\sqrt2 = 8.4853$ for two $\Phi^+$ pairs,
  Bob's Bell measurement, Alice $Z,X,Y$, Charlie $(P\pm Q)/\sqrt2$.
- P2 (B). Real see-saw (no SDP solver installed: cvxpy and picos both missing) stays below 7.66; with rebits
  (dimension 2) somewhat lower, guess 7.0 to 7.6; with dimension 4 near 7.6. Complex see-saw reaches 8.485.
- P3 (C). The Bell instance's measured observables on one walker generate $M_2(\mathbb R)\otimes 1_4$ on
  $\mathbb R^8=\mathbb R^2\otimes\mathbb R^4$; commutant $1\otimes M_4(\mathbb R)$, dimension 16, containing the
  quaternions $D_2(R_a,R_a)$; nothing in the records singles one of them out as "the" i.
- P4 (C). The records build the pair on the real tensor product (64 real dimensions); no record identifies two
  walkers' i's across independent sources; CRY-785's condition is that identification for ONE pair, put in.
- P5 (D). As the records stand (real links, real tensor product, real observables) the value is at most 7.66
  (Renou's theorem; here only a lower bound by see-saw); with the tower's own rebit states and its analyser
  family $A(a)$ alone, well below, guess about $4\sqrt2$ to $5$. With ONE central i shared by all walkers
  (the complexification of run 1741 taken for the whole multi-walker field), $Y = iJ$ exists and the
  tower's own $\psi$ is $\Phi^+$: exactly $6\sqrt2$.
- P6 (D). One i per walker (each walker's field complexified on its own, then real tensor product), each source
  emitting in its own identified sector: real QM again, at most 7.66.

## Tools

No SDP solver (`import cvxpy`, `import picos` both fail); nothing installed. See-saw by eigenvalue steps
(states: top eigenvector; Alice's and Charlie's $\pm1$ observables: sign of the environment operator) and
Riemannian gradient ascent on an orthogonal (unitary) matrix for Bob's four-outcome projective measurement,
ranks fixed per run (equal, and several unequal choices). Files: `renou.py` (functional and see-saw),
`tower.py` (the tower's $L_a, R_a, \mathrm{Rev}, D_2, J_L, J_R, Z$ copied from `CombinedTick.lean`,
`RightHandIsBackward.lean`, `BellOnThePair.lean`), `testA.py`, `runB.py`, `runB2.py`, `runB3.py`, `partC.py`,
`partD.py`, `partD2.py`; outputs `*.out`, `*_results.json`.

## A. The functional (RECONSTRUCTED FROM MEMORY; to be checked against arXiv:2101.10873)

Sources: $\sigma_{AB_1}$, $\sigma_{B_2C}$, independent. Bob: one four-outcome measurement $b=(b_1,b_2)$ on $B_1B_2$.
Alice: $x\in\{1,2,3\}$; Charlie: $z\in\{(j,0),(j,1)\}_{j=1,2,3}$. With
$\langle A_xC_z\rangle_b=\sum_{a,c}(-1)^{a+c}p(a,b,c\,|\,x,z)$ (joint, so $p(b)$ is inside), pairs
$(P_1,Q_1)=(1,2)$, $(P_2,Q_2)=(1,3)$, $(P_3,Q_3)=(2,3)$ and signs $s_1(b)=(-1)^{b_1}$, $s_2(b)=(-1)^{b_2}$,
$s_3(b)=-(-1)^{b_1+b_2}$:
$$T=\sum_b\sum_{j=1}^{3}\Big[s_{P_j}(b)\big(\langle A_{P_j}C_{j0}\rangle_b+\langle A_{P_j}C_{j1}\rangle_b\big)+s_{Q_j}(b)\big(\langle A_{Q_j}C_{j0}\rangle_b-\langle A_{Q_j}C_{j1}\rangle_b\big)\Big].$$
The signs are those of $\langle ZZ\rangle,\langle XX\rangle,\langle YY\rangle$ in the Bell state
$(X^{b_1}Z^{b_2}\otimes1)|\Phi^+\rangle$. Complex strategy: $\Phi^+\otimes\Phi^+$, Bob's Bell basis, Alice $Z,X,Y$,
Charlie $C_{j0},C_{j1}=(P_j\pm Q_j)/\sqrt2$: computed $T=8.485281374238564$, $6\sqrt2=8.485281374238571$
(numeric, $7\times10^{-15}$); $p(b)=1/4$ each. P1 held. The form of the functional and its sign convention are mine;
Renou's paper may label outcomes or settings differently, which does not change the maxima.

## B. Real quantum theory, see-saw (lower bounds only)

| run | dims $(A,B_1,B_2,C)$ | restarts | best $T$ |
|---|---|---|---|
| complex | (2,2,2,2), (4,4,4,4) | 30 | $8.485281 = 6\sqrt2$ |
| real | (2,2,2,2) | 290 | $6.828427 = 4+2\sqrt2$ |
| real | (4,4,4,4), ranks equal / (2,2,6,6) / (1,3,5,7) / (3,3,5,5) | 330 | $6.828427$ |
| real | (4,2,2,4), (2,4,4,2), (8,4,4,8), (8,8,8,8) | 98 | $6.828427$ |
| real, started near the realified complex strategy | (4,4,4,4) | 160 | $6.928203 = 4\sqrt3$ (4 times) |
| real, states fixed to the realified pair (R' below) | (4,4,4,4) | 200 | $6.928203$ |

Best real value found: $4\sqrt3\approx6.9282$, well under $6\sqrt2$ and under the published real bound
$\approx7.66$ (from the diamond's text and memory, to be checked). The see-saw is weak here: random starts sit in
the basins $6$ and $4+2\sqrt2$; whether real theory reaches 7.66 cannot be said from this (the published 7.66 is an
upper bound from a hierarchy, its tightness open by the diamond's text). P2: held in direction (below 7.66),
missed in size (guessed 7.0 to 7.6; found 6.83 to 6.93).

## C. The tower's composition and the observable algebra of one walker

Exact structure, numeric check (`partC.py`), both hands:

- The Bell instance's measured observables on one walker are the analysers $A(a)=\cos2a\,Z+\sin2a\,JZ$, spanning
  $Z$ and $JZ$: two anticommuting real involutions. They generate a real algebra of dimension 4,
  $\mathrm{Cl}_{2,0}\cong M_2(\mathbb R)$, acting as $M_2(\mathbb R)\otimes1_4$ on $\mathbb R^8=\mathbb R^2\otimes\mathbb R^4$;
  its commutant has dimension 16 ($1\otimes M_4(\mathbb R)$); its double commutant is itself (dimension 4).
  On the rebit plane $\mathrm{span}(e_0,Je_0)$ where the pair lives: $Z=\mathrm{diag}(1,-1)$, $JZ=\sigma_x$, commutant
  $\mathbb R$ (dimension 1). So the Bell instance is strictly real: $M_2(\mathbb R)$, not $M_2(\mathbb C)$, not quaternionic.
  There is no third setting $Y$ on the plane.
- In the 16-dimensional commutant lie the three $D_2(R_a,R_a)$ (left hand) or $D_2(L_a,L_a)$ (right hand): the
  "second factor" of CRY-785, a quaternion algebra; each $I$ has $I^2=-1$, $I^{\mathsf T}=-I$, commutes with $Z$ and $J$.
  With one of them $Y=IJ$ is symmetric, $Y^2=1$, anticommutes with $Z$ and $JZ$, and $\{Z,JZ,IJ\}$ generate
  $M_2(\mathbb C)$ (dimension 8, containing $I$, commutant dimension 8). But: (i) $I$ does not keep the rebit
  plane ($PIe_0=0$); (ii) the tower's pair is not in the identified sector of these $I$'s:
  $\langle\psi,(I_1\otimes I_2)\psi\rangle=0$ and $\|(I_1\otimes1-1\otimes I_2)\psi\|=\sqrt2$ for every axis;
  (iii) the $R_a$ do not commute with the tick's coin (CRY-692), and no real $J$ with $J^2=-1$ commutes with the
  tick at all (CRY-692, exact by hand at generic $k$).
- The walk's $K$ (hand swap, $K^2=-1$, CRY-724, CRY-726, CRY-734) joins the two hands of ONE pair and anticommutes
  with the helicity turns $J$ (CRY-724): it is a quaternionic $j$, not an $i$ that commutes with the observables.
  It plays no part in composing two sources.
- Composition in the records: the Lean pair space is the real tensor product $\mathbb R^8\otimes\mathbb R^8$
  (64 real dimensions): `BellOnThePair` (coefficient matrices $\psi_{pq}$, real), CRY-098 ("every real psi on two
  copies of the links"), CRY-097 ("all symmetric involutions"). No record composes two independent pairs; none
  identifies two walkers' i's across sources. CRY-785 puts in, for ONE pair, $(R_z\otimes R_z)\psi=-\psi$, which is
  exactly $K_1\psi=K_2\psi$ for that pair (identification inside a source, not across sources).
- The one commuting i that exists is put in: the central scalar i of the position-space field (run 1741,
  CRY-724: $V(-\vec k)\ne V(\vec k)$, so the one-hand tick is not a real operator on real fields; the field is
  complexified with a central i). It is stated for one walker's field. Whether the many-walker field is
  complexified ONCE (one i for all) or per walker is not said anywhere.

P3 held. P4 held.

## D. The functional within the tower's structure

Sources: source 1 sends the tower's pair $\psi=(e_0\otimes e_0+J_Le_0\otimes J_Re_0)/\sqrt2$ (left hand to Alice,
right hand to $B_1$); source 2 the same pair ($B_2$ left, Charlie right). Bob's Bell basis built from the tower's
own pair on $(B_1,B_2)$ turned by $JZ$ and $Z$.

| composition | observables | $T$ | kind |
|---|---|---|---|
| R0: records as written (real, $\mathbb R^8\otimes\mathbb R^8$), analysers $A(a)$ only, real Bell measurement, 300 BFGS starts over 9 angles | $Z$, $JZ$ family | $6.828427=4+2\sqrt2$ | numeric max |
| R1: records as written, ALL real measurements (see-saw; on the planes and on the full 8 links) | any real | $6.828427$ | lower bound |
| internal i per walker = second factor $I=D_2(R_z,R_z)$ / $D_2(L_z,L_z)$, $Y=IJ$, tower pair | $Z,JZ,IJ$ | $5.656854=4\sqrt2$ | exact value of that strategy |
| R': one i per walker ($\mathbb R^8\otimes\mathbb R^2$, $K_w=1\otimes\varepsilon$), each source emitting in its own identified sector $K_A=K_{B_1}$, $K_{B_2}=K_C$, sources independent (real tensor product); all real measurements | any real | $6.928203=4\sqrt3$ | lower bound; $\le7.66$ by Renou |
| R', the realified complex strategy, Bob's complex Bell basis on $K_{B_1}=K_{B_2}$, conjugate one on $K_{B_1}=-K_{B_2}$ | realified $Z,X,Y$ | $5.656854=\tfrac12(6\sqrt2+2\sqrt2)$ | exact |
| C: one central i for all walkers (complex tensor product), $Y=iJ$ | $Z$, $JZ$, $iJ$ | $8.485281=6\sqrt2$ | exact to $7\times10^{-15}$ |

Under the central i the tower's own pair is exactly $\Phi^+$:
$\langle Z\otimes Z\rangle=\langle JZ\otimes JZ\rangle=1$, $\langle iJ_L\otimes iJ_R\rangle=-1$ (from
$(J_L\otimes1+1\otimes J_R)\psi=0$, so $(J_L\otimes J_R)\psi=\psi$). Nothing else is needed.

P5 held in substance (records as written stay real and below 7.66; the central i gives exactly $6\sqrt2$); its guess for R0 failed: $4+2\sqrt2=6.83$, not about $4\sqrt2$ to 5. P6 held.

## E. Verdict for H-012

(c), with a sharp edge. The records do not fix how two independent sources compose. What decides it is one statement:

> The i of translations (and of the tick, $e^{-i\nu t}$) is ONE scalar for the whole many-walker field: the joint
> state of independent pairs is their tensor product over $\mathbb C$, i.e. every walker's $K$ is the same $K$.

With it the tower is complex quantum theory in real dress and its own pair, own $Z$, $JZ$ and $Y=iJ$ give exactly
$T=6\sqrt2$: no conflict. Without it, as the records stand (real states on $\mathbb R^8\otimes\mathbb R^8$, real
observables, Bell instance in $M_2(\mathbb R)$), or with one i per walker (the χ's own phase $q\mapsto qe^{i\varphi}$ is a
right multiplication, one per χ: the second factor), the tower is real quantum theory in Renou's sense: best found
$4+2\sqrt2$ (records as written) and $4\sqrt3$ (one i per walker), bounded by $\approx7.66$, and the 2022 experiments
that exceed the real bound would falsify it.

Which way the structure points: two ways. The χ's phase is per χ and is the right multiplication (the second factor,
CRY-785), and CRY-785 identifies it only inside one pair: that is the R' picture, real QM. The i that commutes with
everything, the central i of translations of run 1741, is the natural candidate for one global i, since the tick is
one global step of the whole net and its time $t$ is one count for all; but run 1741 put it in for one walker's
field only. So the safety is not in the records: it needs that statement adopted (one put-in), and then $6\sqrt2$
follows exactly.

## Exact / numeric / by hand / from memory

- Exact in structure, checked numerically to $10^{-15}$: the algebras and commutants, $\Phi^+$ form of the tower pair
  under a central i, $T=6\sqrt2$ in option C, $4\sqrt2$ values.
- Numeric lower bounds (see-saw, not upper bounds): $4+2\sqrt2$, $4\sqrt3$.
- From memory or the diamond text, not checked here: the exact functional and its signs; the real bound 7.6605;
  that experiments (Chen et al. 2022 and others) exceed it.
- By hand: the reading of CRY-785's condition as $K_1\psi=K_2\psi$; the reading of the χ phase as right multiplication.

## Slips

- `seesaw` first took $\mathrm{sign}(M^{\mathsf T})$ and transposed Bob's environment: right for real, wrong for complex.
  Caught by the environment test in `testA.py` before any reported number; fixed.
- `partD.py`'s "Bob only" line ran with random fixed $A,C$ (the see-saw did not take initial observables): its number
  (4.717) is void; redone in `partD2.py` with the realified strategy passed in (5.657).
- P5's guess for R0 was too low (6.83, not about 5).

## Limits

- The functional and both bounds are from memory and must be checked against the paper.
- See-saw values are lower bounds; the real optimum is not computed here (no SDP solver).
- Only projective measurements of fixed ranks for Bob; POVMs not tried directly.
- The tower's pair is put in (CRY-778); "two independent sources" means two copies of it with nothing shared.
- The quaternionic part of H-012 (Peres's phase test) is not touched.
