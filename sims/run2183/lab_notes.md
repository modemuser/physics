# run2183: where spin can sit: the hand, the commutant's sl(2), the half-spinor frame; scored against measured ground states (9 Dec 2026, late)

A subagent's run to a brief (9 Dec: 'let's put in spin. Like at some point, we put in charge and it clicked into
place ... So spin snaps into place and informs us where things are'). `predictions.md` (closed before `run.py` was
written), `run.py` (2 s; `PYTHONPATH=. .venv/bin/python sims/run2183/run.py > sims/run2183/out.txt`), `out.txt`
(285 lines), `results.json`, `err.txt` (empty), `draft_record.json` (three drafts), `diamonds_proposed.json` (three).
Nothing outside `sims/run2183/` touched; nothing filed; no git; nothing fetched; data files only read. 27 checks, none
failing in the final script. Setup (section 0, quark roots) executed unchanged from `sims/run2180/run.py`.
Labels: the tick's frame (reading A, CRY-1885), standard order, five places. Exact integers and Fractions.

    E8 > sl(5) x sl(5):  still five e_0..e_4 (colour 0,1,2; weak 3,4),  ring f_0..f_4 (the places)
    240 = 20 + 20 + (10,5) 50 + (5bar,10) 50 + (5,10bar) 50 + (10bar,5bar) 50,   nucleon root {a,b} = e_3 or e_4 - f_a - f_b
    an sl(2) in the places' sl(5): J_z = diag(h_0..h_4), 2h_k whole, sum 0;   m(x) = sum_k h_k <x, P_k>,  P_k = h_k - s5/5

## Searched first
`registry.py find` / `seen.py`: spinor, helicity, half-spinor, 'spin statistics' (0), 'Lorentz inside' (0), Distler,
'mirror generation' (0), 'so(3,1)' (0), supermultiplet (0), 'Z5 grade' (0), 'no additive', 'SU(6)', 'sl(5) irreps' (0),
'Casimir places' (0). On file: CRY-734, CRY-415, CRY-417, CRY-947 (spin 1/2 at E12: Cl(1,3) on the octet, C^16 x C^4),
CRY-602, CRY-650, CRY-735 (spin one, helicity, Bell); CRY-1055, CRY-1083, CRY-978 (matter = half-spinor of a D8;
five SO(10) x SU(4), one per place left out); CRY-1002, CRY-1622, CRY-1886 (mass partners, mass triangles); CRY-403,
CRY-633, CRY-641, CRY-643 (Distler and Garibaldi, 'evaded by incompleteness'); MAT-147 (no additive charge positive on
all four 16s); CRY-1921 (principal so(3) of the places: nucleon root J = 3 + 1, 'half-whole only for some; which so(3)
is space's is not given'); CRY-1931, CRY-1938 to CRY-1940, CRY-1943 to CRY-1945.
NEW relative to these: every class of sl(2) in the commutant with its count of half-whole slots (CRY-1921 had the
principal one and a remark); the D8 frame identified as 'one place left out' with Lorentz in its SU(4) as one of the
classes; the hand as a grade mod 5 and 'no helicity that adds' on nucleon and quark roots (MAT-147 is the neighbour);
the sl(5) x isospin decomposition of a cluster's states with Casimir; the score against measured J-parity; E1 split
into total position plus isovector; the 56 and the 36 by hands.

## MEASURED (registry/data/iaea_ground_states.csv, column jp)
n 1/2+, H-1 1/2+, H-2 1+, H-3 1/2+, He-3 1/2+, He-4 0+, Li-6 1+, Li-7 3/2-, Be-9 3/2-, B-10 3+, C-12 0+, N-14 1+,
O-16 0+, O-17 5/2+. F-17 / O-17 B(E2; 1/2+ -> 5/2+) = 25 / 2.424 = 10.3 (run 2181's out.txt, from registry/data).

## STRUCTURE (exact; every line asserted or printed by run.py)

**1. S1, the hand.** grade(x) = 5 <x, P_k> mod 5 is the same for every k and adds under sums of roots. Sizes 40, 50,
50, 50, 50. Hand = class of the grade: L = {3, 4} (Q, u^c, d^c, places = e^c, electron and neutrino roots),
R = {1, 2} (their opposites: all 20 nucleon roots are R), 0 = the 40 roots of the two sl(5) (gluons, W, X, 20 movers).
100 L, 100 R, 40 with no hand.
- **No helicity that adds exists.** Two L roots sum to an L root (300 pairs) and to an R root (900); u_L u_L d_L of
  three colours on three places sums to a proton root (60 cases), the same root that u_L u_R d_R gives: hand counts
  -3/2 and +1/2 on one root. So the hand is a class mod 5, not a number carried by a sum.
- A proton root (R) has exactly three L partners of its charge at a root's distance: the three places outside its slot,
  p_{ab} - h_k = a neutrino root (Higgs-type). 30 pairs = CRY-1886's 30 mass triangles. By charges (place, proton
  root) is the positron's pair. A neutron root has NO L partner: only movers (grade 0) and other neutron roots.
- Count of S1: 100 L x (2,1) + 100 R x (1,2) = 400 states. Nucleons: 20 roots x 2 spin states = 40 (GUIDE: N = Z = 20).

**2. S2, every sl(2) in the commutant.** The roots at right angles to gluons, changer and s5 are exactly the 20 movers:
the commutant of the standard model in E8 is the places' sl(5) (with Y and Cartan directions).

    class      five places      ten slots (nucleon roots)        half-whole slots   the 24 (movers + 4)
    [5]        2                1 + 3                            0                  1 + 2 + 3 + 4
    [4,1]      0 + 3/2          0 + 3/2 + 2                      4                  0 + 1 + 2 x 3/2 + 2 + 3
    [3,2]      1/2 + 1          0 + 1/2 + 1 + 3/2                6                  0 + 2 x 1/2 + 2 x 1 + 2 x 3/2 + 2
    [3,1,1]    2 x 0 + 1        0 + 3 x 1                        0                  4 x 0 + 5 x 1 + 2
    [2,2,1]    0 + 2 x 1/2      3 x 0 + 2 x 1/2 + 1              4                  4 x 0 + 4 x 1/2 + 4 x 1
    [2,1,1,1]  3 x 0 + 1/2      4 x 0 + 3 x 1/2                  6                  9 x 0 + 6 x 1/2 + 1
    as sl(2) x sl(2), 5 = (2,1) + (1,2) + (1,1):  slots = 2 (1,1) + (2,2) + (2,1) + (1,2)   (the brief's line: yes)
    5 = (2,2) + (1,1): slots (3,1) + (1,3) + (2,2);    5 = (3,1) + (1,2): slots (1,1) + (3,1) + (3,2)

- **Theorem (spin and statistics fail inside).** For every J_z (6561 scanned; by hand: the number t of half-whole h_k
  is even, half-whole slots = t (5 - t)) the number of half-whole slots is 0, 4 or 6, **never 10**. No sl(2) that
  commutes with the standard model makes every nucleon root spin 1/2, and none gives 'A odd <=> J half-whole'.
- Only two kinds of set of roots can be half-whole: the 128 of a D8 with one place left out ([4,1], [2,2,1]), or 112
  roots = the (56, 2) of E7 x sl(2) ([2,1,1,1]: odd product with one mover; [3,2]). 8 or 12 of the 20 nucleon roots.

**3. S3 is a case of S2.** For each place k0 the roots with (5/2)<x, P_k0> whole are a D8 (112, rank 8, products
1, 24, 62, 24, 1): CRY-978's SO(10) x SU(4) with k0 left out (CRY-1083's frame is reading B's; the link by the Weyl
element g was not checked here). With so(4) in the SU(4), 4 = (2,1) + (1,2), i.e. class [2,2,1] with the singlet at
k0: **all 128 half-spinor roots have m = +-1/2 under exactly one of the two sl(2), all 112 whole m.** The 112:
(1,3) + (3,1) + 12 (2,2) + 66 scalars (the gauge roots of SO(10) are scalars, not vectors). Nucleon roots: 8 in the
128 (slot holds k0), 12 in the 112 (Higgs-type). **The price:** the four sixteens of one k0, all of hand L, become
(16, (2,1)) + (16, (1,2)): two copies are the two spin states of one family, two of one mirror family. The copies are
spent on spin, and the Lorentz hand is not the grade's hand. (The known obstruction, CRY-633, in these labels.)
The brief's other two options: an so(3) on three axes of the SO(6) gives 4 = 3 + 1, whole J on all matter; an so(3)
among the SO(10)'s five axes does not commute with the standard model (by hand).

**4. Clusters under sl(5) x isospin.** States of (Z, N) = Lambda^Z(10) x Lambda^N(10); T = |T_z| by subtracting
(Z+1, N-1) (the changer raises T_z and keeps the places' weight); irreps by the alternating sum over S_5; J content by
Gelfand-Tsetlin weights; parity where a swap of the two sl(2) exists.
- He-4, T = 0: 825 states = 15 + 40 + 210 + 560. **The irrep of lowest Casimir is the fifteen, the symmetric square of
  the places, and its five extreme weights are exactly the weights of the 30 closed fours** (6 per place left empty).
  No sl(5) singlet (2A = 8 boxes). Under no class is it J = 0 alone: [5]: 0 + 2 + 4; [3,1,1]: 4 x 0 + 2 x 1 + 2;
  [2,2,1]: 2 x 0 + 2 x 1/2 + 3 x 1. B-10 and A = 5: no singlet either.
- Score (rule fixed in predictions.md: lowest Casimir among T = |T_z|; 14 nuclides):

      class                         holds measured J   is the only J   anywhere   nuclides with every J of the right class   misses (lowest)
      [5]                           4                  0               6          7 (the even ones)     n p d t He-3 Li-6 Li-7 Be-9 N-14 O-17
      [4,1]                         8                  0               12         0                     n p d t He-3 O-17
      [3,2]                         13                 0               14         0                     O-17
      [3,1,1]                       6                  0               7          7                     n p t He-3 Li-7 Be-9 B-10 O-17
      [2,2,1] (= S3)                11                 0               14         0                     d B-10 O-17
      [2,1,1,1]                     9                  0               13         0                     d Li-7 Be-9 B-10 O-17
      [2,2,1] with parity (swap)    11                 0               14         0                     d B-10 O-17
      [3,1,1] with the vector odd   4                  0               7          7                     n p t He-3 Li-6 Li-7 Be-9 B-10 N-14 O-17

  'Holds' is weak: the lowest irreps carry 2.6 to 5.7 different J each ([3,2]'s 13 is 'nearly every J is there').
  **The measured J is the only J for 0 of 14 in every class.** No class has the right class of J on all nuclides.

**5. S1 with spin 1/2 per nucleon root and slots carrying no J** (J = total spin; rule fixed before: like pairs 0, the
odd one 1/2, odd p with odd n in T = 0: 1; parity +): class 14 of 14; **J and parity 10 of 14**. Misses: Li-7, Be-9
(3/2-), B-10 (3+), O-17 (5/2+): the four that need orbital motion (a J carried by the slots as well).
Classes with whole J only, where an outside spin could add: scalar slots [5]: 0, [3,1,1]: 1, [1^5]: 10.

**6. Operators.**
- (a) Qdir, s5, c have product 0 with all movers: J = 0 under every so(3) of the commutant, and diagonal on a cluster
  (Qdir counts Z). A Cartan direction of the still five is not a J = 1 operator. 'No single photon 0+ -> 0+' is NOT
  given inside E8; with S1 it is the photon's spin one at E12 (CRY-602: transverse, helicity +-1), carried, not redone.
- (b) Y = 1/2 on all 20 nucleon roots, so for every cluster and place

      sum_a Q_a <a, P_k> = (1/2) n_k + sum_a T3_a <a, P_k>

  (2000 random clusters). The first part is half the total position: a generator of the places' sl(5) on the whole
  cluster, which cannot leave an sl(5) irrep. The second is an isovector: on the deuteron's 55 states of T = 0 it has
  no matrix element between any two (asserted; in general Wigner-Eckart, by hand). So **E1 between T = 0 states of
  N = Z comes out as the textbook rule**, exactly, once 'position' is a places' operator. E8 itself holds no
  (T = 1) x (J = 1) operator: it is a product, T3 times a mover. J = 1 triples in the 24: 1, 1, 2, 5, 4, 1 by class;
  J = 2: 1, 1, 1, 1, 0, 0.
- Mirror ratio of one nucleon outside an N = Z core, ((e_s + e_v)/(e_s - e_v))^2: bare (1/2, 1/2) infinite; the two
  parts as intensities 1; GUIDE, parts weighted by |s5/6|^2 = 5/6 and |c/2|^2 = 1/2 (k = 5/3): 16; measured 10.3 needs
  k = 1.90; textbook effective charges 3/2, 1/2 (from memory): 9. **No forced number.**
- (c) A like pair: Lambda^2(10 slots) is ONE sl(5) irrep (45). Nothing sl(5)-invariant splits 0+ from 2+. J = 0 in it:
  [5]: 0 (none), [4,1]: 1, [3,2]: 2, [3,1,1]: 3, [2,2,1]: 6, [2,1,1,1]: 12; J = 2: 1, 2, 2, 3, 0, 0. Pairs on disjoint
  slots (15 sets): m = -h_e of the place left out; they fill the weight space (3) of the 45 (H-118: a J = 0 like pair
  exists in every class but the principal one; it is not one set).

**7. The 56.** Convention C1 (k0 left out; u, d of generation j, s of j'): per colour six quark roots {u, d, s} x
{L, R}. Three roots of three colours: 56 multisets, the sum independent of which colour carries which; with the hand
read as helicity (n_R - n_L)/2 the ten flavour contents give ten J = 3/2 and eight J = 1/2: **10 x 4 + 8 x 2 = 56**,
for all 60 conventions. The sums take 50 values (10 roots; |v|^2 = 4: 22, 6: 2, 8: 16, 12: 6).
uud: d_R u_R u_R (3/2) and d_L u_L u_L (-3/2) have |v|^2 = 8: Delta only; helicity 1/2: d_R u_L u_R = proton root,
d_L u_R u_R = two roots at right angles; -1/2: d_L u_L u_R = a place, d_R u_L u_L likewise |v|^2 = 4. Proton and
Delta+ are two combinations of the two patterns at each helicity; the vectors do not say which.
Mesons: 36 = 9 x (0 + 1); sums that keep the hand have helicity 0, sums that flip it +-1. So run 2177's split
(CRY-1931: 32 joining roots keep the hand, 40 doublet roots flip it) is helicity 0 against +-1.

## GUIDE (not results)
- [3,2] holds the shell model's p shell as a shape: 5 = (three places, J = 1) + (two places, J = 1/2), slots between
  them = 1 x 1/2 = 3/2 + 1/2, six slots per kind; but the other four slots are whole (1 and 0) and there is no s shell.
- With spin from outside, [3,1,1] has one scalar slot (2 + 2 nucleons with spin: an alpha in one slot) and nine
  J = 1 slots; not the measured shells (the p shell would hold 18 per kind).
- 20 nucleon roots x 2 spin states = 40: N = Z = 20.
- k = 5/3 against the needed 1.90 and the textbook 2.

## READING
Spin does not snap into place inside E8: the only room that commutes with the charges is the places' sl(5), and there
no sl(2) gives all nucleon roots spin 1/2; the one that gives all 128 half-spinor roots spin 1/2 spends the families
on it. What snaps is the bookkeeping across the modem: a state = (root) x (two-component spinor), hand = chirality,
with the hand's own arithmetic (a grade mod 5) showing that helicity cannot live in the sum. With that one put-in the
class of every nuclear J is right, the 56 and the 36 are counts, hand-keeping against hand-flipping is helicity 0
against 1, and the E1 isospin rule is exact. What it does not give: the orbital part (Li-7, Be-9, B-10, O-17), the
0+ / 2+ splitting, the mirror ratio.

## Put in / forced
- Forced (theorems of the structure): the hand is a grade mod 5 and no additive helicity exists; no sl(2) in the
  commutant gives all nucleon roots J = 1/2 (0, 4 or 6 of ten); the D8 frame's Lorentz costs the copies; E1's split.
- Put in, counted once: 'a state is a root times a two-component spinor of E12's C^4 (CRY-734), the root's hand its
  chirality'. For the nuclear score a second: the pairing rule (like pairs to 0; T = 0 odd pair to 1).
- Not derived here: that the C^4 at E12 attaches to each root this way (CRY-415's factorisation is cited, not redone).

## Predictions against results
P1 (0, 4 or 6, never 10): held; I had the classes [4,1] and [2,2,1] / [3,2] assignments right. P2 held. P3 held; my
wording 'two of each handedness, twice' was loose: it is one family and one mirror, each with its two spin states.
P4 held (L is grades {3, 4}; the neutron root's lack of an L partner as predicted). P5: 'no strict score above 3' held
(0 everywhere); **FAILED**: 'He-4's lowest irrep is the ten' (it is the fifteen that holds the closed fours);
**FAILED**: 'B-10 has an sl(5) singlet' (none in T = 0); 'best holds-score 8 to 10': it is 13 ([3,2]), by breadth.
P6 held (10 of 14, the four misses as named). P7, P8 held; P8's expected failure (no forced mirror ratio) is a
failure of the candidate. P9 held, except I expected J = 0 in the 45 for every class: the principal one has none.
P10 held; distinct sums 50 (I guessed 30 to 40).

## Slips
- First patch of run.py did not apply (a shell variable); the He-4 check was then rewritten to what was found. The
  count 'sets with weight (2,2,2,2,0)' is 21, of which 6 are closed fours (first text said 6).
- The parity sign with the fifth place odd gives the same scores as even on these 14.

## Limits
- 'Lowest Casimir' is my rule for 'ground'; the structure's own ladder |S|^2 is a weight's length and is not
  sl(5)-invariant. The highest-Casimir column is in out.txt (6 to 14 'holds', equally broad).
- Slots: Z, N <= 10 per E8; one E8 only. Parity only where the two sl(2) can be swapped.
- S1's scoring uses spin alone; a proper Lambda^A(2 x 10 x 2) decomposition with an orbital class was not done.
- E12's side (C^4, Cl(1,3), spin one) is cited from CRY-734, CRY-415, CRY-602, not recomputed.
