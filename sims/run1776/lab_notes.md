# Run 1776: does the step make the opposite root the conjugate branch? (the one computation CRY-633 named, against Distler and Garibaldi)

## Searched first
- `registry.py find opposite root conjugate branch walker` (37 records; CRY-633, 641, 644, 658, 661 on top), `registry.py find mirror families chiral sixteen`, `registry.py find forward backward link label reversal` (CRY-636, 680, WAL-169, CRY-561, 670), `registry.py find Majorana real structure conjugation` (CRY-406, 435, 617, 670, QUA-143); `seen.py opposite root antiparticle` (MAP lines of CRY-632, 633, 645, 661, HL-24), `seen.py Majorana reality label` (CRY-403, 406, 408, 436 trials; nothing new). A grep of all records for Distler / Sigma_L / mirror famil / 16bar / vector-like added CRY-015, 054, 122, 150, 193, 557, 561, MAT-158, MAT-159.
- Read in full: CRY-633, 641, 643, 644, 645, 013, 625, 205, 015, 622, 631, 824, 827, 576, 632, 621, 613, 812, 819, 544, 683, 684, 130, 417 (first part), 617, 150, 670, 561, 680; lab notes of runs 1668 and 1670 (1663 through CRY-633); diamonds H-002, H-003; the hypotheses in notes/papers/e12-and-no-go-papers-read-2026-12-01.md (ToE1: G connected compact centralising SL(2,C), both inside E8; ToE2: V_{m,n} = 0 for m + n > 4; ToE3: V_{2,1} complex).
- Code reused (imported, not changed): sims/run1657 (V_L, V_R, T1, T2, Rev, S8, the block phase ph(nu)), sims/run1654/lib54 (nullspace for intertwiners), sims/run1668 (E8 roots in simple-root coefficients, the D5 x A3 orbits, M+), tower/charges.py, sims/run1773/sixlib.py (the five signs, massPair as flip of the first four).
- sims/run1776 was free (ls).

What the records already hold, in short: the 64 opposite roots of M+ are M- (CRY-633); every label assembly reduces to Sigma_L (CRY-641); given H (the meeting along (10,6) roots swaps hands) Sigma_L = M+ follows from the 2-colouring (CRY-644); conj V_L(k, nu) = V_L(k, -nu) (CRY-680, CRY-670: the tick is real at every k); conj V_R(theta) = T2 V_L(-theta) T2^-1 (CRY-622). New here: which grouping of the 16 roots of a root line into walkers the step itself forces, and with it whether the opposite ROOT and the opposite LABEL are the same thing.

## What is tested
A. The 1920 light roots +-(n_j + e): positive or negative in E12's simple roots (exact); which E8 labels each forward and backward link carries; the current m (x) e of a root and of its opposite.
B. The 16 roots of one root line {+-n_j +- e}: the two ways to group them into 8-link walkers: G1 (edge: forward n_j + e with backward -(n_j + e)) and G2 (fixed E8 part: forward n_j + f with backward -n_j + f). With the geometric reversal l -> -l in both: which grouping keeps a sharp charge. Then on G1, with V_L and V_R of run 1657 and the E8 phase as the block phase: the one-particle spectrum per line, all k-independent unitary and antiunitary intertwiners between the walkers on e and -e (both hands, both signs of k and of the phase), the counts of positive-frequency modes per line and on the 128.
C. Whether Rev maps label e to label -e: as a root (within a walker) and as a walker.
D. The charges (Q, T3, Y) of the positive-frequency particles and their antiparticles for each assembly, with the antiparticle given by the antiunitary map found in B (not quoted).
E. massPair (Lean, inside one sixteen) against the (10,6) pairing between copies, on all 16 x 4 x 3.
F. Lorentz: the form on M, its orthogonality to E8, whether any of W(E8) moves M; a discrete boost in Aut(M).

## Predictions (written before any code of this run)
P1 (A, exact) All 960 n_j + e are positive (coefficients theta + e >= 0 on E8's nodes, 1 on node 7 and on nodes 8..6+j), all 960 -(n_j + e) negative. Every forward link carries all 240 labels, so per link the forward roots with matter labels are 64 in M+ and 64 in M- (128 = twice the (16,4)). The opposite root -(n_j + e) has the same current n_j (x) e: at root level the opposite root is the same line traversed backwards (Feynman-Stueckelberg), not a new species.
P2 (B, exact by hand, checked numerically) With geometric reversal, G1 keeps the charge diag(q(e), q(-e)) exactly; G2 makes it anticommute with the step (the E8 part flips each tick, no sharp charge; the E8 phase cancels over two ticks). So the requirement of a sharp charge forces G1, and G1 gives TWO independent walkers per root line: on e and on -e; the walker on -e at phase x is the walker on e at -x.
P3 (B) Antiunitary maps (k-independent intertwiners): Bloch conjugation (identity matrix) maps V_L(k, nu) to V_L(k, -nu), same hand (CRY-680); the LOCAL one (position-space conjugation, conj V(-k)) maps V_L(k, nu) to V_R(k, -nu) only (via T2) and never to V_L(k, -nu). No k-independent UNITARY map takes V_L(k, nu) to V_L(k, -nu). So the local conjugate of the left walker on e is a right walker on -e: the state (label -e, +w) is a different vector from the conjugate of (label e, -w), related to it by an exact symmetry of the step only when the walker on -e is right-handed.
P4 (B counts) Per root line and per hand, the same number of positive-frequency bands on e and on -e (3 moving bands per walker); on the 128 matter labels with one hand everywhere: 128 walkers, 384 positive moving bands at each k, twice the chiral count; no reality condition can halve it (P3: the local conjugation leaves the one-hand set).
P5 (C) Rev maps the root n_j + e to -(n_j + e) inside the walker on e (the E8 part flips with the direction, the walker does not change); it never maps the walker on e to the walker on -e. The only maps between the two walkers are symmetries (w0 = -1 of E8, which lies in W(E8) inside W(E12); and the conjugations of P3), not parts of the step.
P6 (D) One hand on all 128: vector-like (every (T3, Y) of a left particle has a right partner); L on M+ and R on M-: chiral, and the antiparticle of (L, e) equals the particle of (R, -e) in every charge; both hands everywhere: vector-like. The tie of hand to label is needed here (unlike run 1773's kept charges), since T3 and Y see the hand.
P7 (E, exact) For every v in copy a and every b != a: the neutral colourless (10,6) partner of v in copy b has the same five signs as massPair(v) (the same member name), v + massPair(v) is not a root, and the D5 part of v + e2 equals that of v + massPair(v). So massPair is the member part of the crossing: B0 = (J4 - 1) (x) P16 with P16 = massPair (192 lines).
P8 (F) M is orthogonal to E8 in E12 (by construction) and every reflection in an E8 root fixes M pointwise, so no element of W(E8) acts on M; the form on M is (3,1) (CRY-130, Lean); Aut(M) contains a hyperbolic element (a discrete boost) built from reflections in norm -2 vectors n_i + n_j.
P9 (F verdict) STILL ONE BIT, relocated: the opposite root is settled (a component of the same walker, not a species), but the mirror sits on the forward links as n_j + M-, and which hand rides those walkers is not fixed by the step; hypothesis H (CRY-644) fixes it. Two paper sentences: ToE1 is not satisfied (Lorentz on the complement; Lean for the signature, by construction for the orthogonality); in place of a complex V_{2,1} the framework has a local conjugation of the step that pairs (L, e) with (R, -e), chiral if and only if the left walkers sit on M+ only, which follows from H (computed, H assumed).

## Slips (plain)
- a.py first crashed on a malformed assertion (a list put in a set); replaced by a plain orbit check; no result affected.
- b.py carries a dead helper (Dline) from a first draft; never called.
- The first E check in c.py asked every member of the sixteen for 'T3 = 0 on -e2'; only the 8 doublet members should (96 of 192 passed, the other 96 are the conjugate members, whose -e2 is the doublet's conjugate). The check was split in two; both halves pass 96/96.
- b.py also printed 'T2 squared' (not a scalar: T2^2 = 1/4 times a non-scalar in run 1657's normalisation); not used for anything.

## Results (a.py, b.py, c.py; a_results.json, b_results.json, c_results.json)
Standing: A, E and the Lorentz part are EXACT (integers, sympy). B, C and the meeting are NUMERIC to 1e-15 over six random k and two or three field values. D is exact bookkeeping on the tower's charges with the conjugation map taken from B. Nothing here is Lean.

### A. The light roots (exact)
- E12's Cartan matrix rebuilt from the E8 simple roots, $a_9 = n_1 - \theta$, $a_{9+j} = n_{j+1} - n_j$: tree $T_{2,3,9}$, determinant $-3$.
- In E12's simple roots, $n_j + e = (\theta + e) + a_9 + a_{10} + \dots + a_{8+j}$ for all 960 (the E8 coefficients $\theta_i + e_i \ge 0$ because $-\theta$ is the lowest root). So all 960 $n_j + e$ are positive and all 960 $-(n_j + e)$ negative, none mixed (CRY-645's 960/960, now with the explicit formula).
- E8 parts on the links (all four links together): forward: M+ 256, M- 256, (10,6) 240, D5 160, A3 48; backward the same with M+ and M- exchanged. Per link: 64 forward roots with label in M+ AND 64 with label in M-. So the (16bar, 4bar) sits twice in the 1920: as the backward roots $-(n_j + e)$, $e \in M^+$, AND as the forward roots $n_j + f$, $f \in M^-$.
- The current of a root $l = m + e$, the tensor $m \otimes e$, is the same for $l$ and $-l$: $(-n_j)\otimes(-e) = n_j \otimes e$ (all 1920; 960 distinct currents). The opposite ROOT is the same current traversed the other way (Feynman-Stueckelberg at root level).

### B0. Which grouping of a root line into walkers (numeric 1e-15, by hand exact)
The 16 roots $\pm n_j \pm e$ of one line, with the geometric reversal $l \to -l$ in both groupings:

| grouping | walker on label e | reversal | $[Q, U]$ | $\{Q, U\}$ | spectrum depends on the field x |
|---|---|---|---|---|---|
| G1 (edge) | forward $n_j + e$, backward $-(n_j + e)$ | stays in the walker | 0.0 | 1.5 | yes (0.53) |
| G2 (fixed E8 part) | forward $n_j + f$, backward $-n_j + f$ | takes f to -f | 1.5 | 0.0 | no ($10^{-15}$, even after one tick) |

So with the geometric reversal only G1 keeps a sharp charge; in G2 the charge flips every tick and the E8 field drops out of the spectrum altogether (the label is invisible). G1 is also what the tick's block phase is: ph($\nu$) puts opposite phases on the forward and backward blocks, exactly the E8 phases of $n_j + e$ and $-(n_j + e)$ (with $\nu = -x$, $x = \xi\cdot e$). In G1 the line splits into TWO walkers, on e and on -e, with no off-diagonal block (0.0) and
$$U_{-e}(k, x) = U_{e}(k, -x) \quad (0.0).$$

### B1. Every k-independent intertwiner between the walkers on e and -e (8 x 8, six k, x = 0.63; dimension of the solution space)
| map | linear | antilinear |
|---|---|---|
| $V_L(k, x) \to V_L(k, x)$ | 1 (identity) | 0 |
| $V_L(k, x) \to V_L(k, -x)$ | **0** | 1 (Bloch conjugation, identity matrix: $\overline{V_L(k,x)} = V_L(k,-x)$, CRY-680) |
| $V_L(-k, x) \to V_R(k, x)$ | 1 (parity, $T_2$) | 0 |
| $V_L(-k, x) \to V_R(k, -x)$ | 0 | **1 (local conjugation, matrix $T_2$ to $2\times10^{-15}$)** |
| $V_L(-k, x) \to V_L(k, \pm x)$ | 0 | 0 |
| $V_L(k,x) \to V_R(k,\pm x)$ | 0 | 0 |
(the same with L and R exchanged; all errors $\le 3\times 10^{-15}$.)
The local charge conjugation of the step (position-space conjugation, Bloch form $\overline{V(-k)}$) is unique and is
$$ T_2\,\overline{V_L(-k, x)}\,T_2^{-1} = V_R(k, -x):$$
it takes the left walker on e to the RIGHT walker on -e, never to the left walker on -e, and no linear map takes the walker on e to the walker on -e at a fixed field. On the pair space, $C = \begin{pmatrix}0 & M'\\ M & 0\end{pmatrix}K$ has $C^2 = \mathrm{diag}(\lambda, \bar\lambda)$ with $|\lambda| = 1$ (scalar to $3\times10^{-15}$); the free phase of $M'$ sets $\lambda = 1$: without a meeting $C^2 = +1$ is available (run 1670: with the crossing it is +1 only for the signed one).

### B2. The state test asked for
At random $k$, $x = 0.41$: for every negative-frequency eigenvector $\psi$ of the walker on e at $-k$ ("label e, frequency -w, momentum -k"), its local conjugate placed on the label -e:
- into the LEFT walker on -e (plain conjugate): not an eigenvector of $W(k)$ at $+w$: residual 0.72 for all five modes;
- into the RIGHT walker on -e (through $T_2$): an eigenvector at $+w$, residual $\le 2.8\times10^{-15}$ for all five.
So "label -e, frequency +w, momentum k" is a DIFFERENT vector from the conjugate of "label e, frequency -w, momentum -k" (it lives in another slot, overlap 0); when the walker on -e is right-handed the two are related by the step's exact local conjugation, when it is left-handed by nothing local. Under the Bloch conjugation (conjugation times space inversion) the left walker on -e is the image, at the same k: a CP-type map, not charge conjugation.

### B3. Counts
Per walker at $x = 0.63$ the eight bands split 5 positive / 3 negative ($L$, $+x$) and 3 / 5 ($L$, $-x$) (the two flat bands of $x = 0$ are moved off 0 and $\pi$ by the field), so each root line has 8 positive and 8 negative bands in every assembly (the Bloch conjugation makes the line spectrum symmetric). Counted as walkers (Weyl fields), the 128 matter labels give:

| assembly | independent walkers | chiral? |
|---|---|---|
| one hand on all 128 (what "every root on its forward links walks" gives) | 128 | no: mirror |
| both hands on all 128 | 256; 128 after the local reality condition | no |
| L on M+, R on M- | 128; **64** after the local reality condition | yes |

against 64 for a chiral (16,4) and 128 for (16,4) + mirror. The positive-frequency bands: 512 per k on the 64 lines in every assembly; the halving to 256 needs the reality condition, which exists only when the walker on -e has the other hand.

### Meeting (numeric)
The only k-independent $Y$ with $Y V_h(k, x) Y^{-1} = V_{h'}(k, x')^{-1}$: $h' \ne h$ and $x' = x$ (dimension 1, $T_1$, error $1.3\times10^{-15}$); none for $h' = h$; none for $x' = -x$ (0.93). The mass shell $\cos\omega = \cos m \cos\phi$ holds for $V_L(x) \oplus V_R(x)$ ($9\times10^{-16}$) and fails for $V_L(x)\oplus V_R(-x)$ (0.32). So: one hand alone has no meeting and no mass at all; the step's meeting joins a left and a right walker in the same field, i.e. with equal values of every charge that has a field.

### C. Rev
Rev (the block exchange of V*) maps the forward root $n_j + e$ of a walker to its backward root $-(n_j+e)$: the E8 part flips, the walker does not change; no factor of the step (Rev, S8, the turns, the phases) has a block between the walkers on e and -e (0.0). What does connect them: $w_0 = -1$ on E8, which lies in W(E8) inside W(E12) (exact: product of reflections in 8 mutually orthogonal roots is $-1$, and every E8 reflection fixes the $n_j$), a unitary symmetry that also reverses the field; and the two conjugations of B1. Symmetries, not parts of the step.

### D. Charges (exact bookkeeping; the antiparticle of (h, e) is the particle of (other hand, -e), as B1 computed)
| assembly | charge vectors with $N_L \ne N_R$ | $e_L$ $(T_3, Y) = (-\tfrac12,-\tfrac12)$ $[N_L, N_R]$ | $e_R$ $(0,-1)$ $[N_L,N_R]$ |
|---|---|---|---|
| one hand on all 128 | 0 | [4,4] | [4,4] |
| both hands on all 128 (with or without reality) | 0 | [8,8] / [4,4] | [8,8] / [4,4] |
| L on M+, R on M- | 30 | [8,0] | [0,8] |
| the same, identified by the local conjugation | 30 | [4,0] | [0,4] |
In the chiral row the left particles have $T_3 = \pm\tfrac12$ (32) and 0 (32: the conjugate members), the right particles 0 (32) and $\pm\tfrac12$ (32, antiparticles): the pattern of four chiral sixteens. A label set fixed by $w_0$ (closed under $e\to -e$) is vector-like (exact). So the tie of hand to label IS needed here, unlike run 1773's kept charges ($Q$, colour, B - L cannot see it; $T_3$ and $Y$ do).

### E. massPair against the (10,6) pairing (exact, all 16 x 4 x 3 = 192 lines)
- For every v in copy a and every $b \ne a$: exactly one neutral colourless (10,6) partner $e_2$ in copy b (192/192), and $e_2$ has the five signs of $\mathrm{massPair}(v)$ (192/192): the same member of the sixteen, in the other copy.
- $v + \mathrm{massPair}(v)$ is never a root (0/192) nor zero; it has norm 4, five signs $(0,0,0,0,\pm2)$ (the Lean joining weight $2 s_4$ on the fifth slot) plus twice the copy weight in A3; $v + e_2$ has the same D5 part (192/192) and A3 part $w_a + w_b$, a root of the 6 only for $a \ne b$.
- For the 8 doublet members, $-e_2$ has the $Q$ and colour of v and $T_3 = 0$ (96/96: the right partner); for the 8 conjugate members, $-e_2$ has their $Q$ and colour with $T_3 = \pm\tfrac12$ (96/96).
So, exactly: the root crossing is massPair on the member times "another copy" on the family:
$$ B_0 = (J_4 - 1)\otimes P_{16},\qquad P_{16} = \mathrm{massPair},$$
and the right member that CRY-827 reads as "the conjugate inside the sixteen" is, as a root, $-e_2 \in M^-$ in another copy. The two statements are one statement seen through the copy index (the 4 x 4 = 6 + 10, only the 6 in E8).

### F. Lorentz (exact)
- The span M of the four null links has Gram $1 - J$, eigenvalues $1$ (x3), $-3$ (x1): signature (3,1) (CRY-130, Lean). M is orthogonal to E8 in E12 ($n_j\cdot e = 0$ for all 240) and every reflection in an E8 root fixes each $n_j$; so W(E8) acts trivially on M and the isometries of $M\otimes\mathbb R$, the group $O(3,1)$, commute with everything E8 does on its own space.
- The lattice M carries genuine boosts: $s_{n_1+n_2}\,s_{n_3+n_4}\,s_{n_1+n_3}$ (reflections in norm $-2$ vectors, $s_v(x) = x + (x\cdot v)\,v$) is integral, keeps the form, has characteristic polynomial $(\lambda-1)(\lambda+1)(\lambda^2+4\lambda+1)$, eigenvalues $-2\pm\sqrt3$: hyperbolic (its square is an orthochronous boost with eigenvalues $7 \pm 4\sqrt3$, rapidity $2\ln(2+\sqrt3)$). Aut(M) is infinite.
- What the records call the spin part (so(1,3) in sp(4, C), CRY-417) acts on the $\mathbb C^4$ of the links, not inside E8's algebra. Not checked here: the real form of E8's Lie algebra (no algebra was built); the statement is about the lattice and the walk.

## Predictions vs results
P1 right (with the explicit coefficient formula). P2 right, and stronger than predicted: in G2 the field drops out of the spectrum altogether, already in one tick. P3 right (the local map is $T_2$, unique). P4 wrong in its band numbers: I wrote 3 moving positive bands per walker; with a field the flat bands move and the split is 5/3 and 3/5 per walker, 8/8 per line; the walker count (128 against 64) is as predicted. P5 right. P6 right. P7 right (after the split of the check, see Slips). P8 right. P9: the verdict is STILL ONE BIT, but the bit is narrower than predicted: not "which hand rides the forward M- edges" in general, but whether the meeting that gives mass changes the label by a (10,6) root (H) or keeps it (the plain $T_1$ meeting, which gives every label both hands: vector-like).

## Verdict: STILL ONE BIT, and it is hypothesis H
What the step FORCES (computed): (i) a charged walker is the G1 edge, so the opposite root $-(n_j+e)$ is the backward half of the walker on $n_j+e$, the same current, never an independent species; (ii) every link still carries both $M^+$ and $M^-$ as forward labels, so the E12 roots supply 128 matter walkers per hand, twice the (16,4); (iii) the step's only local conjugation pairs (L, e) with (R, -e) (unique, $T_2$, $C^2 = +1$ available), so the mirror can be removed only if the walkers on $M^-$ are right-handed; (iv) a single hand has no meeting and no mass and is vector-like (BROKEN); (v) the plain meeting ($T_1$) joins L and R on the same label, which puts both hands on every label: vector-like (BROKEN); (vi) $w_0 = -1$ of E8 is a symmetry of the light roots that fixes every link, so any rule built from the roots and links alone either gives a label set closed under $e\to-e$ (vector-like) or has two solutions exchanged by $w_0$ (chiral, the choice between them being the hand convention).
What remains, the one choice, and where it sits in the step: the meeting's label map. If the meeting $e^{-imX}$ carries the label across a (10,6) root (H, CRY-644), the 2-colouring of the connected bipartite crossing graph forces $\Sigma_L = M^+$ (or $M^-$, the convention), the content is the chiral (16,4), and the theorem's physical content (no mirror family) is met; if it keeps the label, the content is vector-like with mirror families. Nothing in V*, Rev, S8, the turns or the E12 root set decides between the two; H is a put-in (the Higgs-shaped hop), not derived here.

## The two sentences a paper can say about Distler and Garibaldi
1. Hypothesis ToE1 is not satisfied: in this framework the Lorentz group acts on the span of the four null links, a lattice of signature (3,1) orthogonal to the E8 root lattice inside E12, on which E8's Weyl group acts trivially; no SL(2, C) is placed inside E8 at all. (Signature: Lean, CRY-130; orthogonality and the trivial action: exact, by construction of the lattice and checked here; that the spin part acts on the links' $\mathbb C^4$: CRY-417.)
2. In place of a complex $V_{2,1}$ the framework has a real 248 together with a walk whose unique local conjugation takes the left walker on a root e to the right walker on $-e$; the matter content is chiral, one (16,4) with no mirror, exactly when the mass meeting hops along the Higgs-shaped (10,6) roots, and vector-like (mirror families) when it does not. (The conjugation and the meeting: computed to $10^{-15}$; the chiral count given H: exact bookkeeping; H itself: assumed.)

## What is put in
The tick V_L, V_R, $T_1$, $T_2$ of run 1657; the E8 phase as the block phase (G1, forced here by the sharp charge with the geometric reversal); the Weyl dictionary for naming particles (its antiparticle map now computed); the tower's charge readings and names; which 64 is called M+ (CRY-026, the hand convention CRY-205); hypothesis H for the chiral row.

## Limits
First-quantised, one walker per label, a constant E8 field (no gauge dynamics); k-independent intertwiners only, from six random k; one field value per test; the root-line walk is label-diagonal (the records' Grover coin over all 240 labels mixes lines and has no sharp charge, CRY-641), so the counts are of assemblies, as in runs 1668 and 1670; the real form of E8's algebra and ToE2 were not examined; no Lean; no second read.
