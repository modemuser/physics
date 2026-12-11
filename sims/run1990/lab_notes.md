# Run 1990: frames above twelve (7 Dec 2026)

**Question.** The construction that gives a body at E12 (the day sums of a root under the turn of the chain on nodes
7, 8 and the affine node, laid on four null links), repeated unchanged with longer chains and more links. Do the
generations get more than a direction there?

**Searched first** (`registry.py find` four times, `seen.py` twice; words in predictions.md): nothing on file about
frames of five or more day sums. Built on: CRY-1735, CRY-1737, CRY-1741 (b = m + y, y = -rho(A3), own time a charge),
CRY-1611, CRY-1705, CRY-1751 (every mass table at E12 fails), CRY-251 (the line of six, Lean), CRY-663 (E13 shapes),
CRY-1516 / CRY-877 (a step only for 1, 2, 4, 8 links), CRY-1616, CRY-1598 / CRY-1599 (links). Code reused from
runs 1974, 1976, 1977, 1978.

**Tested.** `run.py` (exact integers and Fractions, sympy for linear solves; `src/python/physics/` read-only), output `out.txt`.
Frame of k day sums: f_i(a) = f(C_k^i a) = <a, C_k^-i b>, v_k(a) = sum_i f_i n_i on the k null links of E_(8+k)
(mutual products -1, checked for E12..E17), b = (3,6,8,15,10,6,3,1) the older day vector, C_k the product of the
chain's reflections (first node first; C_4 = s_0 s_8 s_7). The labels (older = `old_label`; tick's own =
`tick_frame_label`) only NAME roots; the frames are the same vectors in both. Measured values only at the end, from
`sims/run1926/pdg` (the files run 1987 used), as a guide, nothing adjusted.

## Results (STRUCTURE unless marked READING)

**1. The turns and where the recipe stops.** Day sums of b on the nine simple roots: node 1: -2, 2: -3, 3: -2,
4 (hub): +6, 5, 6, 7, 8: -1, affine (-theta): -1. So along the diagram the chain with every day sum -1 is
7-8-0, 6-7-8-0, 5-6-7-8-0 (k = 4, 5, 6) and stops at the hub. Without the diagram: 30 roots have day sum -1; the
chains among them (neighbours' product -1, others 0) number 360, 720, 720, 720 for 3, 4, 5, 6 roots, and none has 7.
Each length is ONE orbit of the group that fixes b (the reflections in the 28 roots of day sum 0, order 1440 =
|W(A1 A2 A4)|): the construction is unique up to the symmetries of the day vector at every k. So the recipe goes on
to k = 7 (E15) with a root that is not a simple root: the chain of five is lengthened at the affine end by
gamma_h = theta - a4 - a5 - a6 - a7 - a8 (same plane as nodes 4..0; the hub's own root has +6 there, this base has -1
six times) or at node 5's end by gamma_g = a1 + a2 + a3 + a4. It stops at k = 7 for a reason of length:
|y|^2 = |rho(A_(k-1))|^2 = k(k^2-1)/12 must be <= <b,b> = 30: 5, 10, 35/2, 28, then 42 > 30. No A7 or A8 of E8,
whatever the chain, gives a ladder frame of eight or nine.

| storey | links k | chain | order | |m|^2 | |y|^2 | y = -rho | m | fixed roots (move a frame along time only) |
|---|---|---|---|---|---|---|---|---|
| E12 | 4 | 7,8,0 | 4 | 25 | 5 | yes | (0,3/2,2,6,5/2,0,0,0) | 40 = D5 on nodes 1..5: SO(10) |
| E13 | 5 | 6,7,8,0 | 5 | 20 | 10 | yes | (-1,0,0,3,0,0,0,0) | 20 = A4 on nodes 1,2,3,4: SU(5) |
| E14 | 6 | 5,6,7,8,0 | 6 | 25/2 | 35/2 | yes | (-2,-3/2,-2,0,...) | 8 = A2 x A1 on nodes 1,3 and 2: SU(3) x SU(2) |
| E15 | 7 | 5,6,7,8,0,gamma_h | 7 | 2 | 28 | yes | -a1 | 2 = +-a1 (an A1 inside colour) |
| E15 | 7 | gamma_g,5,6,7,8,0 | 7 | 2 | 28 | yes | -a3 | 2 = +-a3 |
| E16 | 8 | 3,4,..,0 / 2,4,..,0 / 1,3,..,8 | 8 | 9/8, 2, 9/2 | 231/8, 28, 51/2 | no | | 0, 2, 0 |
| E17 | 9 | 1,3,4,..,0 | 9 | 0 | 30 | no | 0 | 0 |

|m|^2 = 30 - k(k^2-1)/12 for k = 4..7. None of the turns fixes b. The diagram's own six-node chain 4,5,..,0 has the
same plane, m and y as the gamma_h chain (its turn is another Coxeter element of the same A6).
What the turns do: C4 fixes o_X = alpha_5 and cycles the other four older chi (run 1978); **C5 cycles all five**
(X -> 4 -> 3 -> 2 -> 1 -> X); the five older chi are alpha_5 and the four e^c of the older labels, and their frames
at k = 5 are the five cyclic turns of (-1,-5,-4,-3,-2). C6 and C7 do not permute the five (alpha_5 is in the chain).
Older generations: C4 cycles them 1 -> 4 -> 3 -> 2; C5 sends 10 of the 16 states of generation g to generation g - 1
and the rest out of the matter roots (generation 1: 10 to roots that are not matter, 5 to generation 4, 1 to -4).
The tick's own fives (c_i, c'_a) are permuted by none of the turns; place -> place is not a function for any k.
Lengthenings with day sum -1 are NOT unique against the labels: the chain 7,8,0 has four (alpha_6 = the older nu^c
of generation 1; an older u of generation 1; two at the affine end), 6,7,8,0 has two, 5,6,7,8,0 has two. The one
that is perpendicular to colour's nodes 1, 3 and the weak node 2 is unique at k = 5 (alpha_6) and at k = 6 (alpha_5):
the diagram's. At k = 7 neither is (gamma_h keeps node 1, gamma_g keeps node 3).

**2. The frames.** m^2 = -<v,v> = T^2 - sum f_i^2 = ((k-1)/k) T^2 - |s|^2, s_i = f_i - T/k = <a, C^-i y>: holds on
all 240 roots at every k.

| k | ladders F..F+k-1 | time-like | space-like | null | zero | values of |s|^2 (roots) |
|---|---|---|---|---|---|---|
| 4 | 128 | 182 | 56 | 0 | 2 | 0 (40), 4, 5 (128), 8, 12, 16 |
| 5 | 150 | 160 | 60 | 20 | 0 | 0 (20), 10 (150), 20 (60), 30 (10) |
| 6 | 72 | 156 | 84 | 0 | 0 | 0 (8), 27/2, 16, 35/2 (72), 22, 51/2, 30, 40, 48, 99/2, 54 |
| 7 | 84 | 58 | 154 | 28 | 0 | 0 (2), 28 (84), 42, 56, 70, 84, 98 |
| 8 (three chains) | 0 | 24 / 50 / 88 | 216 / 190 / 152 | 0 | 0 | |
| 9 | 0 | 0 | 240 | 0 | 0 | (own time is zero for every root) |

Ladder m^2: (3/4)T^2 - 5, (4/5)T^2 - 10, (5/6)T^2 - 35/2, (6/7)T^2 - 28. At k = 5 the ladders are the 100 roots that
are vectors of the chain's A4 and 50 of the 100 two-index ones (pairs at cyclic distance two: day sums
(2,0,-2,1,-1) + const). At k = 6 only the (6,3,2) of A5 x A2 x A1 and its conjugate: older u and d (all four
generations) and 24 roots that are not matter; no lepton and no right-handed quark is a ladder. Lists of (T, m^2)
and of m^2 by kind, both labellings, are in out.txt.

**3. Own time as a charge (THE QUESTION).** T_k(a) = k <a, m_k>, on all 240 roots, in the older labels
(p1, p3 = the colour labels on nodes 1 and 3; the eight forms Y, T3, p1, p3, B - L, c6, c7, c8 are independent, so
the formula is unique):

  T_4 = -(4 Y + 12 T3 + 8 (p1 + p3) + 10 (B - L))     (CRY-1735 again)
  T_5 = -(15 Y + 15 T3 + 10 (p1 + p3))                 (B - L is gone)
  T_6 = -(18 T3 + 12 (p1 + p3))                        (hypercharge is gone)
  T_7 = -7 p1   (or -7 p3 for the other lengthening)   (weak isospin is gone)

**No term for the generation at any k** (coefficients of c6, c7, c8 are 0, 0, 0; and directly: none of the 16 states
has an own time that differs between the four generations, at k = 4, 5, 6, 7). The reason is one line: m_k is
perpendicular to the chain's plane and the roots that join the generations lie in the plane of nodes 7, 8, 0, which
is inside every chain. (Only the chain 1,3,..,8 without the affine node, which has no ladder, shows a term 9/2 c6.)
Own times of the sixteen states (the same for the four generations), colours in the order (-1,1), (0,-1), (1,0)
for u, d and (-1,0), (0,1), (1,-1) for u^c, d^c:
  k = 5: d 5, 15, -5; d^c 5, -15, -5; e 15; e^c -15; nu 0; nu^c 0; u -10, 0, -20; u^c 20, 0, 10.
  k = 6: d 9, 21, -3; d^c 12, -12, 0; e 9; e^c 0; nu -9; nu^c 0; u -9, 3, -21; u^c 12, -12, 0.
  k = 7 (gamma_h): 7, 0, -7 by colour for every quark; 0 for every lepton.
Tick's own labels: own time DOES depend on the place, at every k, as it already does at k = 4 (run 1977):
<k m, c'_a> for places 1, 2, 3, 4, X = (-2, 4, 4, -2, -4), (-5, 0, 10, 0, -5), (-6, -3, 6, 6, -3) at k = 4, 5, 6. This
is the mismatch between the tick's places and the older chain (no turn here permutes the tick's fives), not a new
effect of the longer chain.
What m^2 sees (older labels): at k = 4 nothing of the generation. At k = 5 six of the sixteen states (d^c three
colours, e, nu, nu^c) have |s|^2 that differs between generations: 20, 10, 10, 20 for d^c, e, nu (generations 1, 4
against 2, 3) and 20, 30, 30, 20 for nu^c; so m^2(e) = 160, 170, 170, 160. At k = 6 ten states: d^c |s|^2 = 40, 22,
16, 22; u^c 22, 16, 22, 40 (d^c's list moved on by one generation); e and nu 99/2, 51/2, 51/2, 99/2; e^c 48, 54, 48,
30; nu^c 30, 48, 54, 48 (e^c's list moved on by one). At k = 7 thirteen states. So above twelve a generation is no
longer only a direction of one fixed length for the states that are not vectors of the chain; the spread is of
order one (16 : 22 : 40 at most).

**4. Generations and places as directions.** A ladder root's spatial parts under the turn are the k cyclic turns of
((k-1)/2, ..., -(k-1)/2): k vertices of rank k - 1 with products
  k = 4: (5, -1, -3, -1) (the disphenoid);  k = 5: (10, 0, -5, -5, 0);  k = 6: (35/2, 5/2, -13/2, -19/2, -13/2, 5/2);
  k = 7: (28, 7, -7, -14, -14, -7, 7).
At k = 5 there are five vertices, cyclic neighbours at right angles; it is not the regular simplex (all -5/2) and not
a flat pentagon. The orbit of the older e^c of generation 1 is e^c_1 -> alpha_5 -> e^c_4 -> e^c_3 -> e^c_2: the four
generations take four vertices and **the fifth vertex is alpha_5, the older chi X**, which had no vertex at E12 (it
was fixed, a frame (-1,-1,-1,-1) of pure time). Per older generation the sixteen states have 1, 3, 6 distinct
spatial parts at k = 4, 5, 6 (at k = 5: one for the ten-type states u, d, u^c, e^c; one for d^c, e, nu; one for nu^c).
At k = 6 the orbit of an older d passes through two roots that are not matter (a_4 + a_5 and the hub's root a_4).
Tick's own labels: ten spatial parts per place and five per pair of places at every k: a place is not a direction
in this frame.

**5. A mass term above twelve.** The frames close, v(a) + v(b) + v(h) = 0, for all triples at k = 4, 5, 6, 7
(0 failures; linearity). Lepton against down in the joining root: EQUAL at every k, and for a reason that no frame
can change: the joining root of (e, i, j) is the same root as that of (d, i, j) (older labels: 12 joining roots for
96 triples), and in the tick's labels lepton, down and up use the same ten roots. Joining root, older labels, by
pair of generations: k = 4: T = -4, m^2 in {4, 8}; k = 5: T = 0, m^2 in {-20, -10}; k = 6: T = -9, m^2 in {18, 42, 54};
k = 7: T = 0, m^2 in {-98, -56, -42, -28}. Up differs from down only by which pairs get which value.
What does change above twelve is on the two sides: at k = 5 the lepton's LEFT root (e: 160, 170, 170, 160) and the
down's RIGHT root (d^c) carry the generation while e^c and d do not (SU(5): the lepton table is the down table
transposed); at k = 6 e: 18, 42, 42, 18; e^c: -48, -54, -48, -30; d: none; d^c three values; u^c the same three values
one generation on. Tick's labels, k = 5: e^c by place 1, 2, 3, 4, X has m^2 = 160, 310, 720, 310, 160 (T = -15, -20,
-30, -20, -15): the widest set of three found, a ratio 4.5 in m^2. Nothing anywhere takes values with a wide
spread. Guide only (sims/run1926/pdg, nothing adjusted): measured m_mu/m_e = 206.8, m_tau/m_mu = 16.8; m_s/m_d = 19.8,
m_b/m_s = 45.1; m_c/m_u = 589, m_t/m_c = 136; m_tau/m_b = 0.42, m_mu/m_s = 1.14, m_e/m_d = 0.11. The frames give
ratios of order one to five and lepton = down in the joining root; they are nowhere near.

**6. Colour and the weak reflection.** v(s_n a) = v(a) - <a, alpha_n> f(alpha_n) w (a shift along time only) on all
240 roots: k = 4: nodes 1, 2, 3, 4, 5; k = 5: nodes 1, 2, 3, 4; k = 6: nodes 1, 2, 3; k = 7: node 1 only (gamma_h) or
node 3 only. So colour and the weak reflection stay shifts along time through k = 6; what leaves the fixed set is
B - L's direction at k = 5 (node 5: SO(10) outside SU(5)), the hub at k = 6 (SU(5)'s leptoquarks; hypercharge
becomes a direction of space), and at k = 7 the weak reflection and one of colour's two. Own times of a quark's
three colours are k f(alpha) = 2k apart (8, 10, 12; 7 at k = 7 where only one colour root is left), the weak pair
3k apart (12, 15, 18). One colour space-like: at k = 4 for u, d, u^c, d^c; at k = 5 for u and u^c only (d has none;
d^c of generations 1 and 4 has two NULL colours, m^2 = 0: 20 null frames in all); at k = 6 again one for each of the
four. At k = 6 the weak pair (e, nu) has own times +9 and -9 and the same m^2: the frame does not tell them apart
in m^2. The clock and the shift on three colours stay through k = 6.

**7. The step.** Turns available / needed (CRY-1516): E12 3/3, E13 0/4, E14 1/5, E15 0/6, E16 7/7, E17 0/8. So five,
six and seven links carry a ladder frame and no step; eight links carry a step and no ladder frame (length: 42 > 30;
the three seven-node chains of the diagram give 0 ladders and 24, 50, 88 time-like frames of 240). Of the storeys
with more than two links, E12 is the only one with both. READING: a frame of five is a body's record that has
nowhere to go: a time-like or space-like vector in a space of signature (4, 1) with no walk that moves it; an
eight-link frame of the chain kind does not exist.

## What it says

| storey | links | chain | |m|^2, |y|^2 | ladders | does own time see the generation (older labels) | shape of the spatial parts |
|---|---|---|---|---|---|---|
| E12 | 4 | 7,8,0 | 25, 5 | 128 | no | 4 vertices, products 5, -1, -3, -1; one per generation, every state |
| E13 | 5 | 6,7,8,0 | 20, 10 | 150 | no | 5 vertices, products 10, 0, -5, -5, 0; four generations and alpha_5; three parts per generation |
| E14 | 6 | 5,6,7,8,0 | 25/2, 35/2 | 72 | no | 6 vertices, 35/2, 5/2, -13/2, -19/2, ..; six parts per generation |
| E15 | 7 | + gamma_h or gamma_g | 2, 28 | 84 | no | 7 vertices, 28, 7, -7, -14, .. |
| E16 | 8 | any A7 | (no ladder possible) | 0 | (one chain without the affine node: yes, 9/2 c6) | none |

**Verdict.** By this construction the generations get a direction at every storey up to E15 and never more than a
direction in own time: own time is a charge of what the chain leaves alone (SO(10), SU(5), SU(3) x SU(2), a piece
of colour), and the generations live inside the chain. What is new above twelve is small: from E13 on the LENGTH of
the spatial part depends on the generation for the states that are not vectors of the chain (two classes at E13,
three values at E14), with a spread of order one, and the fifth older chi gets its vertex at E13. Lepton equals
down in the joining root at every storey, because it is the same root. No hierarchy. Still by hand: which of the
four lengthenings at E13 (the diagram's is the only one that keeps colour and weak as shifts along time; that is a
selection by the labels, not by the frame); the order of the factors in the turn and which link carries which
power; the labels themselves; that these frames are bodies at all where there is no step.

## Predictions: held and failed
Held: orders; none fixes b; day sums (-1 on 5..8 and -theta, +6 on the hub); y = -rho and |m|^2 = 25, 20, 25/2;
no ladder at k = 8, 9 (length bound); C5 cycles all five older chi, C6 does not; the identity for m^2; **own time has
no generation term at any k** and the commutants D5, A4, A2 x A1 with B - L and then Y dropping out; the products of
the vertices at k = 5 and 6; d^c and L in two classes at k = 5; fifth vertex is o_X; lepton = down in the joining
root for the reason given; no wide spread; colour and weak along time through k = 6 with spacings 2k and 3k; the
tick's places seen by own time.
FAILED: (i) 100 ladders at k = 5: there are 150 (two-index roots at cyclic distance two are ladders too). (ii) 'the
recipe stops at k = 6': along the diagram's simple roots yes, but it goes to k = 7 with a root that is not simple,
and the diagram's own six-node plane carries it; I had left this as 'do not know' for other A6 and said the
diagram's did not. (iii) 'more distinct joining values at k = 5 than at k = 4': two at both. (iv) not foreseen: the
lengthening is not unique against the labels (4, 2, 2); null frames at k = 5 and 7; u^c against d^c and nu^c against
e^c moved on by one generation at k = 6; the weak pair's equal m^2 at k = 6; own time zero for every root at k = 9;
E12 as the only storey with both a step and a ladder.

**Slips.** First run crashed on a print helper (`end=`), fixed; the first k = 7 block used the diagram's chain
4,5,..,0 (day sums 6, -1, ..), kept in out.txt as `k7` beside the recipe's `k7h` and `k7g`. The tick's 'five minus
two' rows are printed but were not analysed further.
**Limits.** One labelling of frames (the older day vector and the older chain); the tick's own turn (C4' of run 1976,
which fixes b) was not lengthened. Only the factor order 'first node first' of each turn; other Coxeter elements of
the same chain give the same m, y, own times and ladders but can change m^2 of the roots that are not ladders. The
older generations are the raw copies. No Lean. Measured values a guide only.
**New relative to:** CRY-1735 / CRY-1737 / CRY-1741 (k = 4 only: here k = 5, 6, 7 and the stop at 7 by length; own time
loses B - L, then Y, then T3); CRY-1751 (its 'generations differ only in direction' holds for own time at every
storey; |s|^2 is the first number that sees a generation); CRY-1516 (a step at 1, 2, 4, 8: here set against where a
ladder frame exists); run 1978 (fifth chi fixed by C4: cycled by C5; chains with day sums -1: counted, one orbit).
