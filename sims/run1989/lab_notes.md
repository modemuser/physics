# Run 1989: storey by storey, which ring of the tick feeds the links that the storey adds?

Exact (integers, Fractions, sympy; `src/python/physics/` read-only). `run.py`, `out.txt`, `predictions.md` (closed before the computation), `draft_record.json`.
Labels: the tick's own (reading A) wherever a kind or a place is named. Order of the reflections: standard (4,2,3,5,1,6,7,8,0) unless said; the literal order checked for (a).
Side: the tick (a) is machine side; (b), (c) iterate a Coxeter turn above the stack, which the project files as mixed (no ticks on E12's links): here a probe, not a claim about the machine.

## Searched first
`registry.py find` and `seen.py`: 'ring of two links', 'ten objects', 'Coxeter element boost', 'storey links ring five', 'ring links storey', 'ten objects permutation'.
No record says which ring feeds which link. On file and built on: CRY-1633, CRY-1634 (four rings, 1 + 1 + 2 + 4); CRY-1598, CRY-1599 (links);
CRY-877, CRY-1608, CRY-908 (1, 2, 4, 8 links); CRY-1346, CRY-1170, CRY-1242 (Coxeter element above E8); CRY-1057, CRY-1058, CRY-1059 (the ticks T_j of the links, each a shear -f n_j a day, permuted by S_4);
CRY-1029 (eight links); CRY-1512, CRY-1602 (the frame turns with the links); CRY-1049, CRY-1078 (ten objects); run 1980 (ring of two as a second frame).

## Set-up (section 1 of out.txt)
E_n = E8 + links, n = 9..16 and 18, by a unimodular change of basis; Gram diag(E8, links: 0 on the diagonal, -1 off it). Every vector is (e, c_1..c_k), k = n - 8.
$a_9 = -n_1 - \theta$, $a_{8+j} = n_{j-1} - n_j$. So
- $s_{10},\dots,s_n$ are the transpositions of neighbouring links and do not touch E8;
- $s_9$ alone couples: $s_9(e, c) = (s_\theta e + \sigma\theta,\; c_1 - \langle e,\theta\rangle + \sigma,\; c_2,\dots,c_k)$, $\sigma = c_2 + \dots + c_k$.

Elements studied: (a) the tick, nine reflections (nodes 1..8 and 9) on E_n, standard and literal order; (c) the tick then $s_{10}..s_n$ (ascending and descending): this is a Coxeter element of E_n;
(b) other Coxeter elements (added nodes first; literal $s_1 \dots s_n$; bipartite). For all of them the E8 block is the tick W (standard or literal), the E8 -> links block has rank 1 after one application, the links -> E8 block rank 1 (0 at E9).

## Results

### 2, 3. The coupling
One application, every element, every storey: one form, the bit $g(e) = -\langle W'e, \theta\rangle$, on one link; it is a mixture of all four rings, squared parts (1/30, 1/2, 2/3, 4/5) (sum 2 = $\langle\theta,\theta\rangle$). No single-step form is a pure ring.

(a) The tick alone: only link 1 is ever fed, at every storey. Over a day its form is $-f = -\langle\cdot, b\rangle$: the fixed line, squared length 30, nothing else. The added links are never fed by the tick; they are fixed and feed E8 ($\sigma\theta$ a tick). Link block unipotent, $(x-1)^k$.

(c), (b) exact, with the feedback: the E8 -> links block of $T^m$ (m = k, 30, lcm(30, k)) has dimension k at every storey and cuts NO ring: every row is a mixture; at E12 (k = 4) the four rows project onto all of E8's rings (ranks 1, 1, 2, 4). The span of all link-feeding forms over m is all of E8 (dimension 8) at every storey from E9 on: nothing in E8 is unseen. The E8 block of $T^m$ is not $W^m$ for m >= 2 (feedback through the links' mutual products -1).

Two exact rules do come out.

**Rule 1 (each link its own stack, ticked in turn: one tick, one link; the links' mutual products dropped).** Link j collects the bits of the ticks $t \equiv j \pmod k$:
$$S_{k,j}(\alpha) = \sum_{t \equiv j\ (k)} g_t(\alpha) = \langle \alpha, B_{k,j}\rangle .$$
The span of the $B_{k,j}$ is the fixed line plus exactly the rings whose period d divides k (d | gcd(30, k)); computed for k = 1..10, 12, 15, 30. At k = 2: $B_{2,0} + B_{2,1} = b$, $B_{2,0} - B_{2,1} = 15\,u_2$.

**Rule 2 (the Coxeter element of E_n, exact).** A ring of the tick of period d (2, 3 or 5) is an exact invariant subspace of the Coxeter element (tick then $s_{10}..s_n$), with E8 part purely in that ring, exactly when d | n - 9 (computed n = 9..16, 18). By hand: with eigenvalue $\lambda$, $\lambda^d = 1$, the links 2..k carry $\lambda^{-j}$, and their sum, the feedback $\sigma$, vanishes when k - 1 is a multiple of d. n - 9 is the number of directions of space. The planes are positive (space-like).
The whole element's characteristic polynomial: E10 Lehmer's (no cyclotomic factor); E11 $(x+1)\cdot$; E12 $(x^2+x+1)(x^{10} - x^8 - x^5 - x^2 + 1)$; E13 $(x+1)(x^4+1)\cdot$; E14 $\Phi_5\cdot$; E15 $(x+1)(x^2+x+1)\cdot$; E16 none; E18 $\Phi_3\Phi_{12}\cdot$.

| storey | links | added | Rule 1: rings fed (d divides k) | Rule 2: rings kept by the Coxeter element (d divides n - 9) | pattern asked |
|---|---|---|---|---|---|
| E9 | 1 | 1 | fixed line | 2, 3, 5 (it is the tick) | fixed line: yes |
| E10 | 2 | 1 | fixed + two | none | two: yes by Rule 1, no by Rule 2 |
| E11 | 3 | 1 | fixed + three | two | |
| E12 | 4 | 1 | fixed + two (not three) | three | three: no by Rule 1, yes by Rule 2 |
| E13 | 5 | 1 | fixed + five | two | |
| E14 | 6 | 1 | fixed + two + three | five | |
| E15 | 7 | 1 | fixed | two, three | |
| E16 | 8 | 1 | fixed + two (not five) | none | five: no by both |
All of E8 by Rule 1 only at k = 30 (E38); all three rings by Rule 2 at n - 9 a multiple of 30 (E9, E39).

### 4. The links' own symmetry
(a) link block unipotent. (b), (c), every order tried: the link block is a k-cycle times a shear, not a permutation, with characteristic polynomial
$$x^k - x^{k-1} - \dots - x - 1$$
(k = 2: $x^2 - x - 1$, the golden ratio; k = 4: $x^4 - x^3 - x^2 - x - 1$). None of $x+1$, $x^2+x+1$, $\Phi_5$ divides it at any storey 10..16, 18. The cyclotomic factors sit in the whole element (Rule 2), not in the complement's block.

### 5. The frame by rings at E12
Four forms $(b, b_2, b_{3,0}, b_{3,1}) = 30 P_k\theta$ on the four links, $\langle v,v\rangle = \sum f_i^2 - (\sum f_i)^2$: over the 240 roots 142 space-like, 62 time-like, 16 null, 20 zero (the 20 roots of the turning A4). The counts change with the normalisation (primitive vectors: 110 / 84 / 26 / 20; cos and sin of the ring of three: 120 / 86 / 14 / 20): the lattice does not fix one.
Blind to the ring of five in every variant: in none of the 22 classes (kind, colour, T3) does the frame differ between places; it is a function of the readings on the still five alone (51 frames for 51 readings). It carries colour, weak isospin and hypercharge and no generation.
The project's frame is a different object: its four vectors $C_4^{-i} b$ span a 4-space whose projections on the rings have ranks (1, 1, 2, 3), which meets the rings only in the fixed line, and shares with the frame by rings only b (sum of the two spans: dimension 7). $C_4$ does not commute with W nor with any $P_k$. Parts of $C_4^{-1} b$ by ring: 96/5, 2, 2, 34/5. Kinds: 182 time-like, 56 space-like, 2 zero.
Rule 1's own frame at E12 (residues mod 4) has only two independent forms (fixed, two): 100 time-like, 114 space-like, 26 zero.

### 6. Ten
Literally no: the reduced permutation representation on ten points has dimension 9. Over Q: yes, W is the permutation (5)(3)(2) of the ten objects modulo the two fixed lines (char poly $(x-1)^2 \chi_W$).
Over Z: no. E8 lies strictly between the two permutation lattices (sum zero in each five, index 5; the objects' span, index 5); Smith forms differ ($W - 1$ and $\Phi_5(W)$: cokernel has no 5 on E8, a 5 on both others); E8 is not the sum of its parts in the ring of five and in the rest (index 5).
E18: the Coxeter element's link block has $x^{10} - x^9 - \dots - 1$, not a permutation; the tick alone fixes the links. The permutation (5)(3)(2) of the ten links is the Coxeter element of the sub-chain A4 + A2 + A1 of the added nodes (10..13, 15, 16, 18; nodes 14 and 17 left out), the same type as the tick's three arms; it does not touch E8. $\phi(\alpha) = \sum \langle\alpha, o_i\rangle n_i$ intertwines W with it and keeps length 2 on all 240 roots, with coordinates in fifths: a rational map, not a lattice map. Not taken further.

## What it says
STRUCTURE. The numbers 1, 1, 2, 4 of the rings and of the links added by the storeys with a step do not match row by row. What the structure has instead is divisibility:
a ring of period d is fed by links ticked in turn when d divides the number of links (Rule 1), and is kept whole by E_n's Coxeter element when d divides the number of directions of space n - 9 (Rule 2).
Verdict by row: E9 fixed line: in the structure (on file). E10 ring of two: partly (Rule 1 only). E12 ring of three: partly (Rule 2 only: the Coxeter element of E12 keeps exactly the ring of three, three directions of space; under Rule 1 it sees only the ring of two). E16 ring of five: not found in either; E16 keeps no ring and its links in turn see only the ring of two. E16 is not where the rings run together: that is E38 (thirty links) or E39.
READING. A frame at E12 built from the rings can carry the fixed line, the two and the three (hypercharge, weak, colour in the tick's labels) and cannot carry the place (generation); the project's frame carries generation because its turn of four cuts across the rings.

## Predictions that failed
- 2/3: I expected the exact period block of (c) to keep the residue pattern or grow from it; it is a full mixture (dimension k, no ring cut). The residue rule holds only with the links' mutual products dropped.
- 4: I guessed no cyclotomic factors 'in general'; the whole element has them by the rule d | n - 9, which I had not seen (E12 has $x^2+x+1$). The k-nacci polynomial of the link block was not predicted.
- Held: (a) feeds link 1 only; one-step forms are mixtures; E12 and E16 fail the asked pattern under Rule 1; frame by rings blind to place and different from the project's frame; ten: no literally, index 5 over Z.

## Slips
- 'first order' sum in section 2 of out.txt uses the true link block (with shear), so it is not the residue rule; the residue rule is section 2b. Two buggy print checks removed and the run redone.

## Limits
- Rule 2 computed for n = 9..16 and 18, order (c) only; the reason for general n is by hand. Other Coxeter orders have the same polynomial but conjugated planes (not computed).
- Rule 1 is computed as residue sums of bits; that 'each link its own stack' is the right reading above the modem is not shown.
- Standard order of the tick; literal order only for (a).
- Not in Lean.

## New relative to
CRY-1058 (a day of one link's tick is the shear -f n_j: Rule 1 at k = 1 per link); CRY-1346, CRY-1170 (Coxeter polynomials above E8: here which of the tick's rings each keeps, and the link block's polynomial); run 1980 (ring of two as a second frame: here it is what two, four or eight links ticked in turn collect); CRY-1049, CRY-1078 (ten objects: here the lattice statement, index 5 both ways, and E18's links).

## Next
The Phi_3 plane of E12's Coxeter element: its two vectors (E8 parts (0,0,1,0,-1,0,0,-1) and (3,3,5,6,4,3,3,1), link parts (0,-1,1,0) and (1,-1,0,1)) against the three directions of space and against colour.
