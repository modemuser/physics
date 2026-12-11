# run2172: gamma as a mover let go, made exact; levels, spin and parity (9 Dec 2026)

A subagent's run to a brief (9 Dec: 'what we have not got at all, that we need to shine a strong light on, that is
gamma radiation'). `predictions.md` (closed before `run.py` was written), `run.py` (about 15 s;
`PYTHONPATH=. .venv/bin/python sims/run2172/run.py > sims/run2172/out.txt`), `out.txt` (210 lines), `results.json`,
`err.txt` (empty, exit 0), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2172/` touched; nothing
filed; no git. 24 checks, none failing in the final script.
Labels: the tick's frame (places, proton and neutron roots, changer, movers as CRY-1873, CRY-1885); standard order of
the nine reflections only. Exact integers and Fractions throughout; nothing fitted; no measured energy used.

    A = <S, s5>/3   (s5 = h_0 + .. + h_4, |s5|^2 = 30),    N - Z = -<S, c>   (c the changer, <s5, c> = 0),
    Y = <x, s5>/6,  T3 = <x, c>/2,  Q = <x, s5/6 + c/2>    on all 240 roots (asserted against physics.labels)

## Searched first
`registry.py find` and `seen.py`: 'gamma' (267 records: the Lorentz factor, the post-Newtonian gamma, Gamma matrices;
no gamma ray), 'photon nucleus' (0), 'excited' (5, none nuclear), 'spin parity' (0), 'angular momentum' (9: gravity;
CRY-1569 the atom on the net), 'selection rule' (5: CRY-1746; CRY-1631 the atom's dipole rule), 'multipole' (6, old map),
'nuclear spin' (1), 'shell model' (CRY-1868, CRY-1870), 'isomer' (0), 'spin statistics' (0; CRY-1809). On file for
this subject: only the by-hand note (DECK-PLAN 'Gamma as a mover', `holodeck/nucleus_probes/gamma.py`): the 20 movers
and six unnamed roots have product 0 with s5 and c; a mover moves 0 frames a day; 'not computed: energies, which
rearrangements are allowed, the six unnamed roots'. Built on CRY-1885 (mover = neutral singlet), CRY-1910 (a cluster's
day sees only S; sum G^2 = 6|S|^2 - (3/2)A^2 + (9/2)(N-Z)^2), CRY-1899 (closed four = no exchange pair, no link),
CRY-1868, CRY-1883, CRY-1887 (the series; names by one, two, three places), CRY-1613, CRY-1705, CRY-1631 (light as one
link's frame; sheddings; no neutral root is null).

## STRUCTURE

**1. What can leave with nothing changed.**
- Of the 240 roots exactly 26 have (A, N - Z) = (0, 0): the 20 movers and six others. **The six are the six gluons**:
  colour 8, Q = T3 = Y = 0; they are the movers among the three ADDED places, the same six for both eights. Coloured, so
  not a gamma. All 20 movers: colour 1, Y = T3 = Q = 0, day sum 0 (the tick's label 'nu^c/singlet').
- On eight places: grade 0 is exactly the 56 movers = 20 singlets + 6 gluons + 15 + 15 quark doublets (Q = +-2/3 on one
  eight, -+1/3 on the other, T3 = +-1/2, coloured). With product 0 with c as well: the same 26. Neutral and colourless:
  the 20 only. So eight places add no new candidate.
- All neutral colourless roots of E8: 40 = 20 movers + 10 neutron roots + 10 neutrino roots. So among chronons
  (a root with its opposite) the neutral colourless ones are the 10 mover pairs {m, -m} and the 10 pairs {n, -n}.
- The Cartan part: all eight directions have weight 0. The direction of Q is s5/6 + c/2, |.|^2 = 4/3: it lies IN the
  plane of s5 and c, to which every mover is perpendicular. On a cluster Q(S) = Z = (A - (N - Z))/2. So the textbook
  photon (the Cartan direction of Q) counts protons; a mover is neutral to it and is itself charged only under the
  places' own Cartan (it is a root of the sl(5) of places).
- A mover's pair {m, -m} against the changer's and a place's: mover (Y, T3, Q) = (0, 0, 0), day sum 0, period 5 only,
  sum g^2 = 12; changer (0, 1, 1), day +-(-1)^t, period 2 only (the W: beta); place (1, 0, 1), one bit every fifth
  tick, day sum -6 (e^c). The three kinds are the three ways a root can sit on (s5, c): (0, 0), (0, +-2), (+-6, 0).
- At E12 (physics.frame, four day sums under the turn of four): a mover's frame is (0, ., ., .), first entry its own day
  sum 0, but NOT zero: only 2 of 20 have the zero frame (the movers between places 3 and 4); own time T = 0, +-2, +-6,
  +-8; m^2 = 22 (8), 40 (4), 0 (2), -2 (4), -8 (2). None is null and not zero; none lies on one link. No root at all
  has its frame on one link. So **a mover let go is not light in the papers' sense** (one link's frame c n_j, CRY-1613).
- Pairs of roots whose frames differ on one link (a 'shedding', CRY-1705's form, c = +-4): 608 ordered pairs. None joins
  two nucleon roots of one kind. (16 + 16 join a proton root and a neutron root of different slots: they change Q.)
  But 10 pairs of movers have frame(m) - frame(m') = 4 n_j, all with <m, m'> = -1 (m - m' = 2h_a - h_b - h_c is no
  root): two nucleon roots changing slot TOGETHER, one by m and one by -m', shed exactly one link's frame (320 ways
  for single pairs of nucleon roots); one nucleon root moved twice never does (0 ways).

**2. Excited states as structure.** A cluster = a set of Z proton and N neutron roots; a mover step a -> a + m,
<a, m> = -1, gives a root of the same kind whose slot shares one place (6 a root, 120 in all).

    |S|^2 = 2A + 2 (exchange pairs - links),     one mover:  D|S|^2 = 2 <S - a, m>,     D(sum G^2) = 6 D|S|^2

- The mover graph of every (Z, N) with A <= 8 is connected. D|S|^2 is even, |D| <= 2(A - 1); values met: 0, +-2, .., +-10.
- Levels {|S|^2: states} (mirror nuclei the same): d {2: 30, 4: 60, 6: 10}; t, He-3 {4: 90, 6: 210, 8: 90, 10: 60};
  He-4 {6: 480, 8: 585, 10: 600, 12: 150, 14: 180, 16: 30}; A = 5 (2,3): 8 levels from 8 to 22; Li-6: 10 levels 12 to
  30; Li-7: 11 levels 16 to 38 (no 36); Be-8: 12 levels 20 to 40 and 48 (5 states: two closed fours at one place).
  Number of distinct levels: d 3, t 4, He-3 4, He-4 6, A = 5: 8, Li-6 10 (He-6 9), Li-7 11, Be-8 12 (He-8 8).
  The spacing is 2 in |S|^2 (12 in the day's count sum G^2) everywhere except the two gaps named.
- d: the lowest level is the 30 linked deuterons (no mover lowers them). t: the lowest (4) holds two classes, one
  link and no exchange pair (60), two links and one exchange pair (30).
- **The closed four is not an extreme of the ladder.** |S|^2 = 8, the second level, shared with 555 other fours; from
  each closed four 8 of its 24 mover steps LOWER |S|^2 to 6 and 16 raise it to 10, none keeps it. What singles the 30
  closed fours out is 'no product +-1 at all' (no link and no exchange pair), which is CRY-1899's statement; 'least
  |S|^2' picks 480 other fours, 'most links' 120 others.
- So the counting gives the deuteron and the triton second states, and helium-4 no unique lowest state with a gap.

**3. Spin and parity.**
- The place algebra. A nucleon root has products (1,1,1,0,0) with the five places: the ten slots are the weights of
  Lambda^3(5) of the movers' sl(5), the same for both kinds. Sets of Z and N roots are the weights of
  Lambda^Z(10) x Lambda^N(10): nucleon 10; d = 5 + 45 + 50; t = 5 + 45 + 50 + 70 + 280; He-4 = 10 + 15 + 35 + 2x40 +
  2x175 + 210 + 315 + 450 + 560. **No singlet for any A <= 8** (a singlet needs 5 | A; at A = 5 there is none either).
  Under an so(3) inside sl(5) one nucleon root is J = 3 + 1 (principal, 5 = spin 2), 3 x 1/2 + 4 x 0 (one pair of
  places), 3 x 1 + 0, or 1 + 2 x 1/2 + 3 x 0: which so(3) is space's is not given, and J is half-integer only for the
  odd ones. A cluster (one set) is a weight vector, not a multiplet: the closed four has weight 2h, not 0.
- The layers of the series n(n^2+5)/3 on eight places (pixel 0 the origin, CRY-1887's names), under the principal
  so(3) of the OLDER places' sl(n-1), computed on the actual roots (m = <root, rho>):

      layer n = 2 [1 + (n-1) + C(n-1,2)]:   one place: 2 x (J = 0);   two places: 2 x (J = (n-2)/2);
                                            three places: 2 x (J = n-3, n-5, ..)   = 2 x Lambda^2(spin (n-2)/2)

  Integer J on the triples; the factor 2 is a root and its opposite; the 2n roots named by one or two places are not
  one multiplet.
- Candidate signs for parity on a layer's roots: grade mod 2 is 1 on all three-place names and mixed on the others;
  the day sum mod 2 and S_e mod 2 the same or mixed. None alternates with n. No exact sign found.
- The mover's day: h_i - h_j has g = g(h_i) - g(h_j): -1 on the ticks of place i, +1 on those of place j, empty on
  18; no steady part and no period-2 part (sum g = 0, sum (-1)^t g = 0). The tick carries movers to movers in four
  rings of five, by the ring step 1, 2, 3, 4 of the two places; the ticks between a mover's -1 and its +1 are 4, 3,
  2, 1 mod 5. The adjoint of sl(5) (20 movers + 4) is J = 1 + 2 + 3 + 4 under the principal so(3).

## GUIDE (textbook from memory, marked; measured from `registry/data/iaea_ground_states.csv`; nothing fitted)
- Textbook shell order FROM MEMORY (Mayer and Jensen): for every layer n = 1..8 the triples' J = n-3, n-5, .. tensored
  with ONE spin 1/2 give exactly the j of the shell's normal-parity levels (n = 5: 5/2, 3/2, 1/2 = 1f5/2, 2p3/2, 2p1/2;
  n = 6: 7/2, 5/2, 3/2, 1/2; n = 7: 9/2 .. 1/2), and 2n = 2j + 1 of the shell's one opposite-parity level
  (1p3/2 4, 1d5/2 6, 1f7/2 8, 1g9/2 10, 1h11/2 12, 1i13/2 14; n = 8: 1j15/2 16). Parity by the textbook: (-1)^n on the
  normal part, (-1)^(n-1) on the other. PUBLISHED RELATIVE, from memory and NOT opened: this recoupling of the
  normal-parity levels as an orbital part N - 1, N - 3, .. with a doublet is the pseudo-spin scheme (Arima, Harvey and
  Shimizu 1969; Hecht and Adler 1969). What the structure adds: the orbital part is Lambda^2 of the older places and
  the count 2n is the names by one or two places.
- Even-even nuclei: 859 in the file, 850 with jp given, all 0+ (849 firm, helium-10 '(0+)').
- Odd nuclei one nucleon from a doubly closed one (measured closures 2, 8, 20, 28, 50, 82, 126; 33 in the file), with
  three things IMPORTED, not the structure's: the doublet, the parity rule, and 'normal part first, then the 2n':
  where one (j, parity) is allowed 18 of 22 (15 of 18 firm); where several are allowed 11 of 11. Misses: Tl-207 (1/2+),
  Pb-207 (1/2-), Sn-131 ((3/2+)): the 2n level is not the last filled at 82 and 126; He-9 (1/2+). This is the shell
  model's success with an order put in, not a test of the structure.
- Helium-4's first excited state at 20.2 MeV (from memory, the one number allowed): uniquely high. The ladder has
  nothing of that kind: even spacing, and the closed four in the second level.

## READING (kept apart)
A gamma as 'a mover let go' holds as far as charges go and no further. A mover is the only root that is neutral,
colourless and leaves A and N - Z alone; its day is a pure period-5 object, emptied of the steady part and of period 2,
so letting one go changes neither the cluster's frames a day nor its odd-even count, only where on the ring of five
its bits fall: by 6 D|S|^2 in the day's count. But it is not the papers' light: at E12 its frame is not on one link
and not null, and it is not the direction of Q, which is a Cartan direction in the plane of (A, N - Z). Two readings
stay open and are not chosen here: (a) the gamma is the Cartan direction Q, weight 0, and the mover is what the
nucleus DOES when it emits (the transition, not the thing emitted); (b) the gamma is one link's frame, and then it
takes two slot changes together (the 10 pairs with frame 4 n_j). In both the mover is the transition operator, an
element of the place algebra, and the place algebra is where a spin would have to live. What is missing for spin:
which so(3) of the places is space's; a doublet (the structure has root and opposite where the textbook has spin up
and down); an order of the places (the nine pixels are alike, so 'layer n' and with it parity is put in).
Shapes (the agent's): the series' three kinds of name, one, two and three places, are the textbook's split of a
shell into the level pushed down from above (2n) and the rest, with the rest an antisymmetric square.

## Predictions: held and FAILED
Held: P1 the six are gluons; the 20 neutral and colourless; on eight 26 and 20; Q in the plane of (s5, c); no shedding
between nucleon roots of one kind. P2 d has three levels; closed four neither lowest nor alone; graph connected; steps
even. P3 no singlet for He-4; the layer content and the textbook match (worked by hand before); integer J, no single
multiplet of 2n; no sign found; even-even all 0+. P4 all of it.
**FAILED**: (1) 'a mover's frame at E12 is the zero vector': false for 18 of 20 (the turn of four of physics.frame does
not carry movers to movers); 12 are time-like. (2) 'a singlet of the place algebra exists when 5 | A': there is none
at A = 5 either. (3) 'D|S|^2 up to +-6 for A <= 8': it reaches +-10. (4) 'the sheddings change Y, hence A': the 32
between nucleon roots keep A and change Q. Not predicted: 10 pairs of movers differ by one link's frame; the closed
four has 8 steps down; t's lowest level holds two classes.

## Slips
- First pass: the label's field is `charge`, not `Q` (crash); a check 'the six gluons are differences of the six
  joiners' was wrong as written (they are the movers among the three added places of ONE eight; the same six for both)
  and was restated; the singlet check asserted my failed prediction and was restated; the even-even check failed on
  '(0+)' and was restated to say so; a format bug.
- A line comparing the movers' frames in the literal order used the standard order's 20 roots, which are not the
  literal tick's movers: meaningless, removed. So the frames here are for the standard order only.
- The closed four's check first said 'raises or keeps'; the output shows 8 steps down: reworded.

## Limits
- Standard order only. Frames at E12 change with the order (CRY-1911): the m^2 of a mover's frame and the 10 pairs of
  movers are for this order and this turn of four; own time T is the safer part. Not examined in the other order.
- Five places for clusters (A <= 8); the eight only for part 1 and the layers. Members are distinct roots at one level
  of the stack; no member taken twice.
- The so(3) used for the layers is the principal one of the older places; other so(3) inside sl(n-1) give other
  contents (shown for the five places on a single nucleon root). No so(3) is tied to space here.
- The textbook level order and the two papers on pseudo-spin are from memory; nothing was opened or fetched.
- No energy: |S|^2 is a ladder of the day's count, not of MeV. 'Bound' is not defined in the structure.
- No hostile read.

## What one data set would test this hardest
Excited levels are NOT in the repo (only ground states). Needed: the adopted levels (ENSDF/NNDC, or the IAEA
LiveChart 'levels' table: energy and J-parity of each level), and from it (i) the number of levels below the first
particle threshold for A <= 8, against 3, 4, 4, 6, 8, 10, 11, 12; (ii) the first 2+ energies of even-even nuclei, the
standard table of about 600, against any rule for D|S|^2; (iii) low-lying J-parity near closures. Hardest of all is
(i) for d, t, He-3, He-4, where measurement has 1, 1, 1 and one very high level: the ladder as it stands fails it.

## New relative to which record
The by-hand note: the six are named (gluons); the eight places are done (nothing new leaves); the 'allowed
rearrangements' are the connected mover graph with D|S|^2 = 2<S - a, m>; the frame at E12 of a mover is computed and
is not light's. CRY-1885: adds Q's direction against the movers. CRY-1910: its formula turned into a ladder, 6 D|S|^2
per mover. CRY-1899: the closed four is the 'no product +-1' four but not an extreme of |S|^2. CRY-1868, CRY-1883,
CRY-1887: the names by one, two, three places decomposed under the older places' so(3), and set beside the textbook's
levels. CRY-1705, CRY-1631: no root's frame is on one link; pairs of movers are.

Next computation: the 10 pairs of movers with frame 4 n_j in the other order of the reflections and with the turn of
four conjugated; if they survive, which clusters can make such a double step and what D|S|^2 it carries.
