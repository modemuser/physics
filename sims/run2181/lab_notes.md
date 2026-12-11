# run2181: the measured gamma transitions as tables, and two readings of a nuclear gamma against them (9 Dec 2026)

A subagent's run to a brief (9 Dec: gamma radiation and excited states are the focus; 'finding these very data
rich targets helps us enormously'). `predictions.md` (closed before `run.py` was written; only the headers and three
rows of each file had been seen), `run.py` (23 s; `PYTHONPATH=. .venv/bin/python sims/run2181/run.py >
sims/run2181/out.txt`), `out.txt` (1181 lines), `results.json`, `err.txt` (empty, exit 0), `draft_record.json` (three
drafts), `diamonds_proposed.json` (three). Nothing outside `sims/run2181/` touched; nothing filed; no git; nothing
fetched; the data files only read. 13 checks, none failing in the final script. Run 2174's sections 0 to 3 (objects,
group, thresholds) are executed unchanged from its file.
Labels (Part B): the tick's frame (CRY-1885), standard order, five places (20 nucleon roots, Z, N <= 10). Exact
integers and Fractions there; floats only for measured medians and ratios.

    Qdir = s5/6 + c/2,   Y = <x, s5>/6 = 1/2 on every nucleon root,   T3 = <x, c>/2 = +1/2 (proton root), -1/2 (neutron root)
    P_k = h_k - s5/5,    n_k(C) = sum over members <a, P_k>,   sum_k n_k = 0,   sum_k n_k^2 = |S|^2 - (3/10) A^2 - (1/2)(N - Z)^2
    one mover m = h_i - h_j on member a (place i in its slot, j not; the new slot free):  n_i + 1, n_j - 1,  D|S|^2 = 2 (n_i - n_j + 1)

## Searched first
`registry.py find` / `seen.py`: 'B(E2)' 0; 'Weisskopf' (CRY-439: Wigner-Weisskopf named as not done); 'multipolarity'
0; 'first 2+' (two lines of run 2172 naming it as a test not done); 'isoscalar' (two lines of run 2177); 'effective
charge' 0; 'mirror transitions' 0. On file for this subject: CRY-1919, CRY-1920 (movers, the ladder of |S|^2),
CRY-1925, CRY-1926 (orbits, state rules, measured levels), CRY-1932, CRY-1933 (the two readings), CRY-1936, CRY-1937
(volume), CRY-1940 (like pairs). Not on file: any measured gamma transition, B(E2), mirror ratio, E1 isospin rule;
the occupation vector; one-mover steps counted by orbit and by kind; pairing as a matching of slots.

## PART A: MEASURED (IAEA files in `registry/data/`; these stand whatever the structure says)
The file: 299,105 gamma rows, 2,288 nuclides; 936 rows have no end level index. 99,493 rows carry a multipolarity
(60,609 firm, without brackets), 15,059 a mixing ratio; B(E2) 13,059, B(M1) 7,250, B(E1) 5,238, B(M2) 774, in
Weisskopf units. **The uncertainty columns of the strengths are empty**: no error bars anywhere below.

**A1. Coverage** (firm transitions / nuclides | firm or tentative):

    E1 6,206 / 891 | 11,969      M1 7,212 / 834 | 11,988      E2 16,211 / 1,284 | 28,194      M1+E2 10,295 / 1,039 | 18,421
    E0 333 / 161 | 415           E0 with others 307 | 465     E3 305 | 709     M2 168 | 511     M3 40    E4 14    M4 80    E5 8
    dipole or quadrupole without character (D, Q, D+Q) 16,498 | 20,193;   either-or 2,410;   other mixtures 522
    by A (rows; firm; E1, M1, E2, M1+E2 firm):  A <= 16: 641; 156; 45, 60, 24, 15     17..60: 42,748; 5,548; 409, 414, 885, 1,233
                                                61..150: 136,898; 27,977; 2,268, 2,247, 7,679, 4,631     > 150: 118,818; 26,928; 3,484, 4,491, 7,623, 4,416

Even-even nuclei with a 0+ ground state and a 2+ level: **673** (the 2+ firm in 528; it is the first excited level in
648); with a 4+ 619; with B(E2; 2+_1 -> 0+_1) **410**. Closures 2, 8, 20, 28, 50, 82, 126:

    class                                    nuclides   E(2+_1) keV: quartile, median, quartile   B(E2) W.u. (n): q, median, q   R42 (n): q, median, q
    doubly magic                                8         3832   3973   6917                      (6)   2.2   4.3   5.8          (6)   1.09 1.26 1.45
    one of Z, N magic                         115         1068   1333   1577                      (61)  3.6   8.5   11.5         (95)  1.44 1.64 1.86
    neither magic, one two away               182          613    729    970                      (105) 9.4   16.8  25.8         (169) 1.98 2.23 2.37
    Z and N both four or more from a closure  368           98    252    476                      (238) 33.6  78.7  152          (349) 2.33 2.66 3.22

Along a chain (same Z or same N) a magic number against its neighbour two away: E(2+_1) is higher at the closure in
**212 of 227**, B(E2) lower in **89 of 103**, R42 lower in **174 of 187**. R42 over the 619: below 1.6: 56; 1.6 to 2.4:
278; 2.4 to 3.0: 157; above 3.0: 128 (8 above 10/3). Doubly magic: He-4 27,420 keV; He-10 3,240; O-16 6,917 (B(E2) 3.1);
Ca-40 3,904 (2.2); Ca-48 3,832 (1.84); Ni-56 2,701 (5.8); Sn-132 4,041 (5.5); Pb-208 4,086 (8.4). The full table over the
chart (673 lines) is in `out.txt`, section A1, and in `results.json`. The textbook pattern is in THIS table, with a
factor 16 in the median energy and 18 in the median strength between the closures and mid-shell.

**A2a. 0+ -> 0+.** 357 rows with both J-parities firm 0+ (178 nuclides): label E0 313, [E0] 14, (E0) 15, none 15. No row
has an E1, M1 or E2 label and none has a B value. 22 carry a relative intensity; ten rows with no label carry a gamma
intensity (O-18 3634, S-34, Cl-34, Se-78, Pd-106, Cd-114, Sn-114, Gd-154, Dy-162 twice): entries of the table to be
looked at by hand, not single photons by its own labels. The table's own consistency: of 18,109 rows with a firm E1,
M1 or E2 label and firm J-parity at both ends, 10 break the triangle or the parity rule (E1 3 of 4,097, M1 5 of 3,613,
E2 2 of 10,399).

**A2b. Shares among firm labels** (E1, M1, E2, M1+E2; and among the three pure ones only):

    A <= 16 (156):      28.8 %  38.5 %  15.4 %   9.6 %      |  34.9  46.5  18.6
    17..60 (5,548):      7.4 %   7.5 %  16.0 %  22.2 %      |  23.9  24.2  51.8
    > 60 (54,905):      10.5 %  12.3 %  27.9 %  16.5 %      |  20.7  24.2  55.1

**A2c. Mirror pairs** (Z, N) <-> (N, Z), the same transition by (J-parity, order of that J-parity) at both ends, firm
J-parity, r = B(proton-rich) / B(neutron-rich); all pairs are listed in `out.txt`:

    B(E2): 77 pairs, 24 pairs of nuclides, A = 10..54 | quartiles 0.75, 1.52, 3.33 | within a factor 1.25: 9, 1.5: 20, 2: 34, 3: 48, 10: 68; beyond: 9 | r > 1: 53, r < 1: 24
    B(M1): 55 pairs, 21, A = 7..39  | 0.66, 1.31, 4.42 | within 2: 29, 3: 32, 10: 46 | r > 1: 34, r < 1: 20
    B(E1): 28 pairs, 9, A = 13..39  | 0.63, 1.37, 8.26 | within 2: 11, 3: 14, 10: 20 | r > 1: 15, r < 1: 13

(72 of the 77 E2 pairs have gamma energies within 20 % of each other; the figures do not change on that subset.)
B(E2; 2+_1 -> 0+_1) of the twelve even-even mirror pairs: C-10/Be-10 1.19, Ne-18/O-18 **5.33**, Mg-22/Ne-22 2.04,
Si-24/Ne-24 0.67, Si-26/Mg-26 1.14, S-30/Si-30 1.48, Ar-32/Si-32 1.48, Ar-34/S-34 1.09, Ca-38/Ar-38 0.74, Ti-42/Ca-42
1.68, Fe-50/Cr-50 1.35, Ni-54/Fe-54 0.90: median 1.27, ten of twelve within a factor 2. Odd A, turned to
r_odd = B(odd proton) / B(odd neutron): 44 pairs, quartiles 0.53, 1.54, 3.33; above 1 in 27, below in 17. One nucleon
outside O-16: F-17 25 against O-17 2.42 W.u. (1/2+ -> 5/2+): r = 10.3, **and the neutron's is not zero**.
ADDED AFTER THE FIRST PASS (not in predictions.md): even-even nuclei with only neutrons outside closures (Z magic, N
not): 31 nuclides, B(E2; 2+_1 -> 0+_1) quartiles 3.2, **9.0**, 12.1 W.u.; with only protons outside (N magic, Z not):
30 nuclides, 4.4, **8.45**, 11.5. Ratio of medians 1.07. By closure (neutrons open | protons open): 8: 1.8 | 8.5;
20: 3.6 | 6.7; 28: 10.0 | 5.5; 50: 12.4 | 8.4; 82: 3.8 | 11.0.

**A2d. E1 in N = Z** (A <= 60; transitions, nuclides, median B(E1) W.u.):

    N = Z even-even 128, 11, 8.9e-5     N = Z odd-odd 243, 8, 1.8e-4     |N - Z| = 1: 381, 32, 3.8e-4     = 2: 346, 24, 3.2e-4     >= 3: 426, 51, 1.6e-4
    control B(E2): 2.2, 2.7 | 4.7, 3.9, 4.0          control B(M1): 0.014, 0.049 | 0.062, 0.055, 0.041
    by the isospin column of the levels (N = Z, both ends given):   T 0 -> 0: 132, median 5.65e-5     0 -> 1: 46, 4.75e-4     1 -> 0: 33, 3.2e-3

Nuclide by nuclide, the median of an N = Z nuclide is below its neighbours' (A within 1, |N - Z| <= 2) in 17 of 19,
ratio of medians quartiles 0.10, 0.19, 0.67. So: E1 between T = 0 states is weaker by a factor 8 than T 0 -> 1 and
by 57 than T 1 -> 0 in the same nuclei, and by about 7 than in the |N - Z| = 1 neighbours. By group medians alone the
factor is 4 (even-even) and 2 (odd-odd), and M1 is lower in N = Z even-even by the same factor 4 (control).

## PART B: STRUCTURE (exact; asserted in run.py)
**B3. One mover on a cluster.**
- The occupation vector: a nucleon root has <a, P_k> = 2/5 at the three places outside its slot, -3/5 at the two of
  it, the same for both kinds. For every set: sum_k n_k = 0 and sum_k n_k^2 = |S|^2 - (3/10)A^2 - (1/2)(N - Z)^2. So
  **candidate (ii) is candidate (i)**: the change of the occupation vector's squared length under a mover is D|S|^2,
  nothing new. A step raises n_i by one and lowers n_j by one, and D|S|^2 = 2 (n_i - n_j + 1): a mover that moves a
  member from the fuller of two places to the emptier lowers |S|^2.
- A step needs the new slot free of a root of the same kind. Steps by proton roots summed over all sets:
  C(10,N) x 60 x C(8,Z-1). The proton share of all steps is Z/A only for N = Z (Li-7: 352,800 of 756,000 = 7/15,
  not 3/7): **FAILED prediction** (I had not counted the blocked steps).
- **The ring displacement is not a label.** Whether a mover joins places one or two steps apart on the ring is kept
  by only 10 of the 120 permutations of the places. Up to the symmetry an observer does not see (CRY-1925), reading
  I's moment 'Q x displacement' is Q x (a step), and reading II's is 'a step'. The multipole order is not in it.
- Counts (sets | levels by |S|^2 | orbits | pairs of orbits joined by one mover: II, I | pairs of levels joined) against
  MEASURED bound levels and gammas among them (thresholds as run 2174):

      He-4   2,025 |  6 |  19 |    66,    66 | 10      measured  1 level,  0 gammas        O-16 (its holes) the same | 5 levels, 8 gammas
      Li-7  25,200 | 11 | 251 | 2,778, 1,382 | 29                2 levels, 1 gamma (478, M1(+E2))      N-13 (holes): 1 level, 0
      Be-7  25,200 | 11 | 251 | 2,778, 1,569 | 29                2, 1 (429, M1)                        C-13 (holes): 4 levels, 6
      Li-8  30,240 | 11 | 296 | 3,438, 1,658 | 32                2, 1 (981, M1)                        N-12 (holes): 1, 0
      Be-8  44,100 | 12 | 236 | 2,640, 2,640 | 33                unbound                               C-12 (holes): 2 levels, 1 (4440, E2)
      B-10  63,504 | 13 | 327 | 4,021, 4,021 | 36                5 levels, 10 gammas (its own hole partner)

  Holes (Z, N) <-> (10 - Z, 10 - N) give identical counts (asserted), where the measured ones differ (C-13 6 against
  Be-7 1; O-16 8 against He-4 0). In N = Z nuclei readings I and II join the same pairs of orbits (asserted). Every
  pair of neighbouring levels and most pairs up to D|S|^2 = +-10 are joined: **no selection rule in the count**.
  Both readings overcount the measured gammas by three orders; the count does not decide between them.
- The structure's own mirror ratio under reading I (Li-7 against Be-7: steps from one set of orbit O into O' by a
  proton root against by a neutron root): of 5,556 ordered pairs of orbits 2,418 are reached by proton roots only,
  2,792 by neutron roots only, 346 by both (342 of them equally). **So bare reading I gives r = 0 or infinity on 94 %
  of the transitions between orbits** (Li-8: 94 %; He-6: 90 %), r = 1 on nearly all the rest.
- Orthogonal pairs and the volume V across a step (d, t, He-4, Li-6; table in `out.txt`): V can stay, rise or fall
  with any sign of D|S|^2; He-4: 7,200 steps change V at D|S|^2 = 0 and 5,280 keep V with D|S|^2 != 0. From a closed
  four (V = 16) every step lowers V (to 12 or 4). V is a second label, independent of |S|^2; for A >= 7 it is 0.

**B5. Pairs, 0+ and the first 2+.**
- A like pair on disjoint slots: p_S + p_T = h_e + c, n_S + n_T = h_e - c (30 pairs, asserted), occupation vector
  n_k = delta_ke - 1/5: **not zero**. It is the vector of one place: fixed by the 24 permutations of the other four
  places, not by S_5. pp + nn at one e: 2 (delta_ke - 1/5). So a pair is NOT a scalar of the places; what it forgets is
  its slots (CRY-1940), what it keeps is its fifth place e.
- Sets with n = 0 (S in the plane of s5 and c) exist exactly when 5 divides A: (2,3) 150 of 5,400; He-10 (2,8) 75 of
  2,025; (4,6) and (6,4) 780 of 44,100; B-10 1,044 of 63,504; C-15 type (6,9) 70; Ne-20 the one set. None for He-4,
  Be-8, C-12, O-16.
- Pairing as a matching: the ten slots with 'disjoint' as the link are the **Petersen graph** (15 links, 3 at each);
  a kind is fully paired when its slots have a perfect matching. Fully paired sets: He-4 225 of 2,025; Be-8 5,625 of
  44,100; C-12 18,225; O-16 all 2,025 (eight of ten slots always match). The lowest level of |S|^2 holds paired sets
  in every case but is not made of them (except where all sets are paired): **the pair count |S|^2 does not prefer
  pairs; the gap between paired and unpaired sets is 0** (2 only for (2,10), (6,10), (10,6), (10,2)).
- Breaking an isolated pair: of a member's 6 steps, 2 put the fifth place into its slot and the pair stays a pair
  with another fifth place (D|S|^2 = 0: h_e + c -> h_e' + c); 4 make the two share a place (product 0 -> 1,
  D|S|^2 = +2). (predictions.md said 'always +2': a slip by hand.) In a cluster the least pair-breaking D|S|^2 from
  the lowest paired level is 0 or 2.

## GUIDE (nothing fitted)
E(2+_1) against the structure's labels, even-even with Z, N <= 10 (15 nuclides with a 2+ in the table): least
pair-breaking D|S|^2 = 0 for He-4, He-6, He-8, Be-6, Be-8, Be-12, C-12, C-14, O-12, O-14; 2 for He-10, Be-10, C-10,
C-16, Ne-16; none for O-16, O-18, Ne-18, Ne-20 (every set paired). Measured E(2+_1): He-4 27,420; C-14 7,012; O-16
6,917; O-14 6,590; C-12 4,440; Be-10 3,368; C-10 3,354; He-10 3,240; He-8 3,100; Be-8 3,030; Be-12 2,109; O-18 1,982;
O-12 1,968; Ne-18 1,887; He-6 1,797; C-16 1,766; Ne-16 1,770; Be-6 1,670; Ne-20 1,634. Rank correlation -0.16 (least
break), -0.50 (gap). **Nothing in these labels follows the measured trend**; the closures at 2 and 8 are not in them.

## Item 4: the verdict (READING of measured facts; kept apart)
Stated before looking: I (bare: only proton roots shed) r spread over orders, 0 or infinity for one odd nucleon;
II (blind to charge) r = 1 exactly, and no preference of N != Z over N = Z in E1.
- **Against bare reading I**: nuclei with only neutrons outside closures shed E2 as strongly as those with only
  protons outside (median 9.0 against 8.45 W.u., 31 and 30 nuclides); O-17's single neutron has 2.4 W.u.; the
  even-even mirror pairs have median r = 1.27. The structure's own bare I would give 0 or infinity on 94 % of orbit
  transitions.
- **Against reading II**: r is not 1 (E2 within a factor 1.25 in 9 of 77; the proton-rich member is the stronger in 53
  of 77; F-17 / O-17 = 10.3), and E1 knows N - Z: T = 0 -> 0 in N = Z is weaker by 8 to 57 than transitions that
  change T. A direction blind to the kind cannot give that.
- **Neither as stated.** What the table asks for, in the structure's words: both parts of Qdir = s5/6 + c/2 act, but
  apart. The s5 part gives every nucleon root the same Y = 1/2 (it is blind to the kind, like reading II's P_k); the
  c part gives +-1/2. In a dipole the equal part is the motion of the whole and drops, leaving c alone: the E1 rule
  (reading I's own, by hand, as predicted). In E2 the equal part dominates: neutrons shed nearly as protons. Bare I
  has the two parts with equal weight (1/2 + 1/2 and 1/2 - 1/2 = 0), and the data do not. Nothing on file gives the
  weights; 'effective charges' is the textbook's name for them.
- With no error bars in the file and the levels of mirror nuclei matched by order only, the spread of r (quartiles
  0.75 to 3.33) is an upper bound on the true spread.

## Predictions: held and FAILED
Held: A1 (order E2 > M1 > E1 among pure labels; closure pattern; numbers of the medians as guessed: above 1 MeV and
below 10 W.u. at closures, below 0.5 MeV and above 30 away), A2a (E0 labels only, a few hundred), A2b (E1 and M1
largest for A <= 16, E2 rising), B3's identity (ii) = (i), holes, I = II on orbits for N = Z, overcounting by orders,
B5's 'a pair is not a scalar; n = 0 only when 5 | A', 'the label is 0 or 2 nearly everywhere', the verdict 'neither'.
**FAILED**: (1) 'fewer than half of the rows carry a multipolarity' held, but M1+E2 is larger than M1, not comparable;
(2) A2c: 'most E2 pairs within a factor 3' is 48 of 77, but 'median between 0.5 and 2' hides that only 34 of 77 are
within a factor 2: the spread is wider than I expected; E1 'near equal' FAILED (11 of 28 within a factor 2);
(3) A2d: 'lower by a factor 10 or more' FAILED for the group medians (4 and 2); it holds only with the isospin
labels (8 to 57); (4) B3: the proton share of steps is not Z/A (blocked steps); (5) B5: 'breaking a pair always
costs +2': two of six steps keep the pair. Not predicted: the ring displacement is no label under S_5; the Petersen
graph; that the structure's bare I is 0 or infinity on 94 % of orbit transitions.

## Slips
- `end_level_idx` is empty on 936 rows: first run stopped there; a helper added.
- A leftover `C(10, 0)` (Counter called as a binomial) stopped the first run in B5; removed.
- Two checks asserted my by-hand guesses (share Z/A; always +2) and failed; restated with what was found, said above.
- The closed-kind comparison (Z magic against N magic) was added after the first pass and is marked so.

## Limits
- Measured side: no uncertainties in the file; tentative J-parities left out of the mirror matching (with them: 96 E2
  pairs, median 1.43); mirror levels matched by (J-parity, order), which can mismatch above the first few levels;
  Weisskopf units are the same for both members of a mirror pair, so r is a ratio of reduced strengths. Isospin is
  given for few levels. 'First 2+' takes a tentative (2+) where it is the lowest (145 of 673).
- Structure side: charges and sums only; no spin or parity, so E1 against E2 against M1 is not in a step; the
  argument 'the equal part drops in a dipole' is by hand and uses the textbook's centre of mass, not a computed
  statement. Five places, standard order. No energy: |S|^2 is a label, not a level scheme. No hostile read.

## New relative to which record
- CRY-1920 (clusters joined by movers; levels of |S|^2): adds the occupation vector and the closed form
  D|S|^2 = 2 (n_i - n_j + 1); steps counted by orbit and by the kind moved; blocked steps; holes on transitions; the
  ring displacement is no orbit label; V and |S|^2 are independent across a step; the measured gammas beside it.
- CRY-1933 (the places' four read the slot; I or II 'not decided here'): adds the measured answer (neither as stated),
  the identity that makes the places' part of a cluster the occupation vector, and that bare I is 0 or infinity on
  94 % of orbit transitions.
- CRY-1940 (a like pair forgets its slots; 0+ 'not shown'): adds that the pair keeps its fifth place (not a scalar of
  the places), the Petersen graph of slots, the 1/3 of steps that carry a pair to another place, and that |S|^2 has
  no pairing gap.
- CRY-1926: the measured table grows from levels to transitions (first 2+, B(E2), R42 for 673 even-even nuclei).

Next computation: the two parts of Qdir separately on a cluster: the c part's sum over a mover step (it is the
changer's count Z - N, which a mover does not change: so what carries an isovector dipole at all?), against the
T = 0 -> 1 E1 strengths of the N = Z nuclei.
