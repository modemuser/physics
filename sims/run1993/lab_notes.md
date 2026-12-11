# Run 1993: where a charged lepton and a down quark differ in the closed triangle (7 Dec 2026)

**Question.** In a mass term a + b + h = 0 (left state, right state, joining root) every table tried gives the charged lepton and
the down quark of a generation the same joining root and so the same masses (CRY-1751, run 1990). Locate every place where the
two differ. No mass formula, no fit. Files: `predictions.md` (closed before running), `run.py`, `out.txt`, `results.json`.

**Searched first.** `registry.py find`: 'lepton down quark joining root', 'mass term triangle'; `seen.py`: 'B-L own time colour',
'lepton versus down quark difference'. Built on CRY-1736 (old labels, 96 triples), CRY-1739 (tick labels, 30 + 90 + 60 triples),
CRY-1735 / 1740 (own time as a charge), CRY-1622 / 1627 (joining roots), CRY-1751. Not on file: the leg-by-leg lepton minus down in
frame, own time, spatial part, m^2; whether h is the same ROOT (not only the same m^2); the sets of joining roots per left state.

**Enumerated (exact, integers and Fractions; sympy for linear solves).** OLD labels (copies 1..4, e, d, e^c, d^c; h any root):
12 lepton triples (ordered pairs of copies i != j), 36 down triples (3 colours each). TICK labels (generation = place k of the
ten-type root; the ten neutral L roots on the pairs P of the five places, k off P): 30 lepton triples (L(-1) + e^c), 90 down
triples (Q(-1/3) + d^c). Every lepton triple is paired with its three down triples of the same (i, j) resp. (P, k).
Quantities: frame v, own time T, spatial part 4s, m^2, height, counts (E, Q), day sum, E8 products of the three roots and with
alpha_7, alpha_8, theta, E12 products of the three frames, both labellings. Also every closing (b, h) of every left state, with h
any root of E8.

## Results (STRUCTURE unless marked)

**R0. Closure.** v(a)+v(b)+v(h) = 0 on all 12 + 36 + 30 + 90 triples. In both labellings the joining ROOT h is the same root
for the lepton and for each of the three colours of the down quark (old: 36 of 36, tick: 90 of 90), hence one frame, one T_h, one
m^2(h). So for the pair (lepton triangle, down triangle): dv_a + dv_b = 0 exactly, dv_a := v(a_L) - v(a_D): the difference is ONE
vector that moves from the left leg to the right leg; the sum a + b (= -h) is blind to it. Every symmetric function of the pair
(a, b) is the same for the two terms (T_a + T_b, m^2(a+b), height of a + b: 0 differences in 36 and 90).

**R1. The place (answer to 1).** A root-level quantity that differs while h is the same: every quantity of a SINGLE leg: kind, E
and Q of the root (differ on 90 of 90 tick, 27 of 36 old), day sum, height (89 of 90, 36 of 36), T, m^2, the E12 products
<v_a,v_b>, <v_a,v_h>, <v_b,v_h> (89, 87, 87 of 90), the products with alpha_7, alpha_8, theta (54 of 90 tick; 0 of 36 old); the
spatial part (57, 61 of 90 tick; 0 of 36 old: one generation, one spatial part). Quantities of the three roots that NEVER differ:
the E8 products <a,b> = <a,h> = <b,h> = -1 (forced by the norms), everything about h, everything about a + b. The legs differ,
the triangle's closure does not. (The leg quantities differ trivially for any two different roots; what matters is the next two.)

**R2. Old labels: the difference is pure observer's time, with the colour clock.** dv_a = (dT_a / 4) w exactly on 36 of 36
(w = n_1+..+n_4; e and d of one copy have the same spatial part; no spatial difference). dT_a = T(e) - T(d_c) takes 8, 16, 24 on
the three colours (36 triples, 12 each); dT_b = -dT_a = -24, -16, -8. In the charges (the fit T = -4Y - 12T3 - 8(p1+p3) -
10(B-L), no generation term, checked on all 128 matter roots and reproducing all 36): dY = -2/3, dT3 = 0, d(B-L) = -4/3, so
**dT_a = -4 dY - 10 d(B-L) + 8 (p1 + p3)_D = 8/3 + 40/3 + 8 (p1 + p3)_D = 16 + 8 (p1 + p3)_D**, with (p1+p3) = -1, 0, 1 for the
three colours of the quark. Since dY = d(B-L)/2 here, the colour-free part is -12 d(B-L) = 16: B-L enters twice (through Y and
through its own coefficient). The colour term is the clock of three with own times 8 apart (CRY-1734/1735).

**R3. Tick labels: not pure time; colour is not an 8-clock; the place term carries the difference.** dv_a is pure time on 6 of
90 only; dT_a takes 13 values (0 to 24), 34 distinct vectors dv_a of 90. T is NOT a function of the charges alone in the tick
labels (no exact solution of T = aY + bT3 + c.w + d(B-L) on the 100 ten/five roots); with the places it is exact and unique:
T = -20 Y - 4 T3 - 2 w0 + sum_{p in places} g_p, g = (2, -4, -4, 2, 4) on places (1, 2, 3, 4, X); the coefficient of B-L is 0 and w1
has 0: the five-bar has two places, the ten one, and the place count does the work B-L does in the old labels. The whole frame is
linear: **v = Y V_Y + T3 V_T3 + w0 V_w0 + w1 V_w1 + sum_{p in places} V_p** (nine fixed vectors, printed in out.txt, 0 failures on
100 roots; B-L not needed). The leg difference, exact on all 90:
**dv_a = -(2/3) V_Y - w0 V_w0 - w1 V_w1 + (V_S - V_k)**, S = pair of the lepton's left state (the two places the down's d^c holds),
k = the place of e^c / of Q, with S, k, P a partition of the five. T-part: dT_a = 40/3 + 2 w0 + g_S - g_k. The three colours of a down
quark have own times (g_k, g_k - 2, g_k - 2) up to the common shift: spacing (0, 2), not 8 (the tick's colour reflection is not the
old one; CRY-1740's clock is the OLD colour), and only 3 distinct spatial parts across colours. Lepton and down are the same pair of
places S and k with the roles ten / five-bar exchanged: lepton (L on S, e^c at k), down (Q at k, d^c on S).

**R4. Joining roots: forced or several (answer to 2).** For FIXED (a, b), h = -(a+b) is unique (trivial). For a FIXED left state the
closings are several, and the counts differ: tick, lepton left state: 3 closings (h on a pair inside the complement of S: 10 left
states, all 3); down left state (Q at k): 6 (h on any pair off k; 15 left states, all 6); old labels: 3 for e and 3 for d, h any root,
all of the kind Higgs_10_6. But the SET of joining roots is the same: the ten (tick; 10 = 10, equal) and 6 of the old 12 (6 = 6, equal).
Per joining root: 3 lepton triples and 9 down triples, ratio 3 = the three colours (old: 12 lepton and 36 down triples over 6 joining roots, ratio 3). So no:
lepton and down do NOT have different sets of joining roots; with one joining root fixed (one Higgs on P) each generation k has
exactly one lepton triangle and three down triangles (one per colour), all on that root.

**R5. The colour sum (answer to 3).** (a) Whole triangle: sum over the three colours of (a_D + b_D) = 3 (a_L + b_L) = -3 v(h), exact,
both labellings (12 and 30 triples): the colourless set of down triangles is the lepton's triangle times 3 (with the same joining
root counted three times). (b) Single leg, old labels: S_a - 3 v(a_L) = -12 w, S_b - 3 v(b_L) = +12 w, the same for every pair (i, j):
a fixed vector, pure time (the colour-free part 3 * 16 / 4 = 12, the three colour terms 8 (p1+p3) cancel). (c) Single leg, tick labels:
S_a - 3 v(a_L) = 2 V_Y + 3 (V_k - V_S) (30 of 30), 2 V_Y = (-12, -48/5, -44/5, -48/5), not a fixed vector (18 distinct, pure time on
0 of 30), only its first component (-12) is the same everywhere; the part independent of the generation is 2 V_Y, the generation enters
through the places S, k.

## Predictions: held and failed
- P1 (tick: same h root) HELD, 90 of 90. P2 (dv_a + dv_b = 0, sums blind) HELD.
- P3 (old: h may differ as root) FAILED: the same ROOT on 36 of 36 (I guessed same frame, different root for some colour).
- P4 structure HELD (pure time, three values 8 apart, formula in B-L and colour), numbers FAILED: I wrote -12, -20, -28 and the code has
  8, 16, 24; the formula 16 + 8 (p1+p3) is right, my T(e) = -18 came from a note's sign (the positive-copy e of these runs has T = +18).
- P5 (tick: spatial part in dv) HELD (pure time on 6 of 90).
- P6 HELD (products of the three roots, sums, h alone: never differ; legs: always).
- P7 HELD (3 against 6 closings per left state; same set of joining roots), 'down up to 6' exactly 6.
- P8 old: structure HELD (fixed pure-time vector), value FAILED (I wrote 15 w, the value is -12 w: my own arithmetic slip on T_mid);
  tick HELD (not pure time).
- P9 HELD in form for old; for tick the formula has the place term.

## Slips
- The first draft of the dT formula test in `run.py` called the sign of B-L from a table that drops the sign for conjugate kinds; the
  fix is the `BL()` function used throughout.
- A leftover line in `vform` (an unused list) is harmless.

## Limits
- Older labels: standard order, the turn of four; tick labels: the same turn of four, `tick_frame_label`. Frames only; the mass
  term's amounts, kept sectors and brackets are NOT in this run (only the closed triangle of roots).
- The place decomposition of the tick frame is a fit to 100 roots with 9 unknowns for 400 equations, exact: a structural statement,
  but it is a basis choice (one-hot places); other bases may read the same vector differently.
- Pairing of a lepton triangle with down triangles is by (i, j) resp. (P, k); the generation labels in the two labellings are not
  identified with each other (CRY-1665, CRY-979).
- Not Lean. READING (not claimed): that the leg difference vector is where a lepton-down split could enter a mass term.

## New relative to which record
CRY-1736 / CRY-1739 (same triples, but differences only by m^2 per generation): the h is the same ROOT, the difference is a single
vector moving from leg to leg, with formulas in the charges and the places; the counts of closings per left state; the colour sums.
CRY-1735 (T as a charge): used; the tick-label version (T needs places, B-L coefficient 0) is new. CRY-1751: this locates where the
'lepton = down' identity could be broken: not in h, not in a + b, only in how a + b = -h is split into legs.
