# run2175: predictions, closed before run.py was written (9 Dec 2026)

Question: members of a cluster on NEIGHBOURING LEVELS of the stack.
Is there a parameter-free criterion on affine clusters under which a closed four plus two or three more holds
(Li-6, Li-7, Be-7; He-6; He-8, Li-8, B-8) while a four plus one (A = 5) and two fours (Be-8) do not?
Labels: the tick's frame (CRY-1885), standard order, five places, 20 nucleon roots. Exact integers.

Searched first (registry.py find, seen.py): 'levels of the stack' (CRY-1910, CRY-1911, CRY-1925, CRY-1926: all
name it as not done), 'affine roots cluster' (0), 'alpha + delta' (0), 'frames apart' (CRY-230, CRY-263, CRY-841:
none on clusters), 'imaginary root' (19, all E10/E11 multiplicities, none nuclear), 'null root photon' (0),
'co-presence same frame' (0). On file: CRY-1875 (one closed four, all members starting in ONE frame: spread 0 on
162, 1 on 378, 2 on 360 of 900 ticks), CRY-1910 (B(a,b) over the whole day), CRY-1926 (one level: beside a closed
four exchange - links >= 0). Nothing on clusters with members on different levels.

## Definitions, fixed here
Affine real root (a, m) = a + m delta. <(a,m),(b,m')> = <a,b>; <delta, anything> = 0.
A cluster = Z proton nodes and N neutron nodes, DISTINCT as affine roots (a, m); m in {0, 1} (K = 2, the main
table) and in {-1, 0, 1} (K = 3, the check). Pairs:
- link: <a,b> = -1 (sum a real root at level m + m'); exchange pair: <a,b> = +1 (difference a real root);
- null pair: a = b, m != m' (difference (m - m') delta). [a = -b never occurs among nucleon roots.]
- |S|^2 = 2A + 2(EX - LK) + 4 DUP; level sum m(S) = sum of m.
Running level (CRY-1875's convention): L_t(a, m) = m + sum_{s=1..t} g_s(a), t = 1..30, g_s(a) = <W^s a, theta>.
Pair quantities, d = m - m':  c(a,b;d) = #{t : L_t equal};  B_same(a,b;d) = sum over those t of g_t(a) g_t(b).
Criteria (value of a cluster = sum over its pairs; e(Z,N) = the least value; threshold thr(Z,N) = least
e(fragment 1) + e(fragment 2) over all splits in two; BOUND iff e < thr; number of states = number of distinct
values below thr; class = unbound / one / some):
 (a1) EX - LK, a null pair counting 0 (the brief's literal form);   (a2) EX - LK + 2 DUP = (|S|^2 - 2A)/2;
 (b)  minus the sum over pairs of c (co-presence of pairs);  (b-all) C_all = ticks on which ALL members share a
      frame, greatest over placements; bound iff C_all > 0, one state;
 (c)  the sum over pairs of B_same;
 (d)  closed sets: d1 S in the integer lattice of the places (any level sum); d2 every pair orthogonal or null
      (the stack's form of 'one block', R12); states = orbits under S_5 (S_5 x Z_2 at N = Z) of finite multisets.
The four-plus-rest form (F), for Z, N >= 2, A = 5..8 (14 nuclides): clusters that contain a closed four (finite
parts all products 0); Delta_F = least value of such a cluster - least value of a closed four alone; bound iff < 0.

## Predictions
1. Setting. Products do not see levels, so links and exchange pairs are those of the finite parts: the ONLY new
   thing in the pair algebra is a root twice (a null pair), and the capacity of five places becomes 20 K.
   Sums: S_affine = S + m(S) delta: delta is central, so closure 'through delta' puts no condition on levels.
2. (a1), four-plus-rest, by hand before running: beside a closed four a new root r has products with sum >= 0
   (CRY-1899), a copy a' of a member has all products 0. But a copy a' and a root r linked to a, with pattern
   (1,0,0,-1) and the -1 at a, give 0 + (-1) = -1. This needs rest = one proton and one neutron at least. So I
   predict Delta_F(a1): A = 5 0 (unbound, right); Li-6 -1 (bound, right); He-6, Be-6 0 (He-6 WRONG); Li-7, Be-7
   below 0 (right); He-7, B-7 >= 0 (right); Li-8, B-8 below 0 (right); He-8, C-8 >= 0 (He-8 WRONG);
   Be-8 below 0 (WRONG: measured unbound). 11 of 14. So: lithium and A = 5 yes, beryllium-8 no.
   (a2): the copy costs 2: nothing beside a four goes below 0; as run 2174.
   (a1) as a general threshold rule: dominated by doubled linked pairs (p, p', n, n' on two levels: 4 links, no
   exchange: -4), so 'helium-4' becomes a doubled deuteron and not the closed four. Guess: fails A = 5 (bound).
3. (b) pairs: co-presence is not negative and fragments can be set on other levels, so nearly everything is bound,
   A = 5 and Be-8 and the dineutron included: fails. (b-all): C_all falls smoothly with A; I do not know whether it
   is 0 anywhere for A <= 8; no notch at 5 and 8 expected. CRY-1875's 162/900 must reproduce at all offsets 0;
   with offsets a four should reach more than its offset-0 value (guess: best four 9 to 12 of 30).
4. (c) B_same: I do not know. Guess (60 per cent): binds A = 5 as well: fails.
5. (d): d1 holds iff N = Z, with or without copies (T3): Li-6 and Be-8 closed, Li-7 not: fails both ways.
   d2: copies make 'one block' possible above four (a four and copies of its members): A = 5..8 with Z, N <= 4 all
   get one-block sets at K = 2: fails at A = 5 and Be-8; He-6 (4 neutrons needs 2 copies) yes.
6. Overall: NO criterion of this list gets lithium and keeps both A = 5 and Be-8 unbound. Best: F(a1), 11 of 14.
7. Excited states by frames: (a) is blind to offsets (no candidates at all, or K^A of them: no count). (b), (c):
   several offset values below threshold for most nuclides, not 'exactly one for Li-7, Be-7, Li-8 and none for
   d, t, He-3, He-4, Li-6'. Predicted to fail.
8. Gamma: a change of offset of one member sheds (a + m delta) - (a + m' delta) = (m - m') delta: an imaginary
   root: null, product 0 with every root, no bits (the tick fixes delta), no charge; root space of dimension 8.
   It is NOT a real root, so not a lone chronon (a + m delta); it is the sum of the two halves of a chronon k levels
   apart, (a, m) + (-a, k - m), for any of the 120. Differs from run 2172's mover (a real root, norm 2, 12 bits a
   day, changes the finite set) and from the E12 shedding (one link's frame).
