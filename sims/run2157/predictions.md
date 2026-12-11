# run2157: predictions, closed before any computation (9 Dec 2026)

Written after the search and after reading `notes/NUCLEUS.md` sections 4 and 5, the four probes and CRY-1834 to
CRY-1836, before `run.py` existed. Where a number is already on file (CRY-1834, run 2153) the prediction is only
"it reproduces"; those are marked [on file]. The others are mine.

## A. The structure
1. [on file] 6 roots can join the five places; 3 join each six; 9 sevens, 6 of them take one more; 2 sets of eight;
   none takes a ninth. Expect: reproduces.
2. Three-fillers 20, 20, 35, 56 on 5, 6, 7, 8 places. Expect: reproduces, and for EVERY set along every chain, not
   only the one chain `places9.py` walks (by hand: e_i + e_j + e_k on the m chosen indices of an A8).
3. [on file] Sorting 56 + 56 + 56 + 28 + 28 + 8 + 8 on both sets of eight. Expect: reproduces.
4. Brackets from the three-fillers reach 72, 72, 126, 240. Expect: reproduces. Mine: the 126 is exactly the roots
   orthogonal to one root (an E7), the 72 exactly the roots orthogonal to an A2 (an E6). On five places the 72 is
   the same set as on six? I do not know; guess: the same set for the six that contains the five only if the
   sixth place is... no firm guess.
5. [on file] The six joiners are one ring of six under the tick, neighbours 0, others +1; the two eights are the
   five with every second joiner, exchanged by the tick, kept by two ticks. Expect: reproduces.
6. [on file] Frames a day: the five -6, the six -5. Expect: reproduces.
7. Kinds as levels: neutron roots fill three and proton roots fill six on one set, exchanged on the other.
   Expect: reproduces. Mine: the kind of a nucleon root is the sign of sigma = <a, u2> (the drift class), so the
   kind is not a choice of mine; and 'which set is the one' is a convention (the two are exchanged by one tick).
8. "Three three-fillers add to a place": the probe's count (run 2153 quotes 529 triples) is, I predict, an artefact
   of how the probe orders its loop. By hand: three three-fillers a, b, c on eight indices with a + b + c a root
   have products (-1, -1, 0) and the unordered count is 56 x 15 = 840, all summing to places. Two three-fillers:
   280 pairs, all six-fillers.

## B. Uniqueness
9. All sets of five roots with product +1 two by two are one orbit of E8's Weyl group: 483,840 =
   696,729,600 / 1440, with 1440 = 5! x 12 (the five span an A5; what is orthogonal to it is A2 + A1, Weyl order
   12). The sets of eight are one orbit: 17,280 = |W| / 8!. So every count in 1 to 4 holds for every five. The
   statements 5 to 7 (the tick) hold only for the five the tick keeps (and, mirrored, for their opposites):
   CRY-1685 has that only these are kept.
10. The other order of the nine reflections in `src/python/physics/tick.py` (LITERAL_ORDER): same counts, same ring of six,
    same -6 and -5. (All 256 orders are conjugate, CRY-258; I expect no surprise.)

## C. The series and the '+ m - 1'
11. Computed part: C(m, 3) for m = 6, 7, 8 are the three-fillers (20, 35, 56); at m = 5 the three-fillers are
    2 C(5, 3) = 20 (both kinds), so 'C(m,3) of a kind' is 10 there. For m = 2, 3, 4 and for m = 9 nothing in the
    probes counts C(m, 3): at m < 5 it would have to be on subsets of the five (I expect C(m,3) of each kind:
    0, 1, 4), at m = 9 there is no ninth place.
12. The '+ m - 1'. By hand, before running (this is my one candidate that I expect to work):

        C(m, 3) + (m - 1) = C(n, 1) + C(n, 2) + C(n, 3),   n = m - 1     (Pascal: C(n+1,3) = C(n,3) + C(n,2)),

    and on eight places 8 + 28 + 56 are exactly the places, the six-fillers and the three-fillers, so
    2 (8 + 28 + 56) = 184 = 240 - 56 = every root that is not a mover. So I predict: for a set S of n of the
    eight places, the roots 'named by one, two or three places of S' (the place; the root against-six or
    six-filling whose pair is in S; the three-filler whose triple is in S), with opposites, number
    2, 6, 14, 28, 50, 82, 126, 184 for n = 1..8. If this holds, then the series' last term 184 is a count INSIDE
    E8 (eight places, all roots off the movers), 126 is seven of the eight, and the first term with no count is
    258. That would cut against the reading 'each closure from 28 on is one more place, 184 needs a ninth'.
    On five places I expect 50 = 2 (5 + 10 + 10): places, proton roots, neutron roots, with opposites.
13. Other candidates for m - 1 (expect none to work, except the trivial one): a class of roots by its products
    with the m places having m - 1 members (the write-up says none); the rank of the movers' system A_(m-1)
    (trivially m - 1; a dimension, not a class of roots); the joiners left (6, 3, 1, 0); on the ring of six:
    orbit counts and the joiners' products; on the stack: frames a day of the places (-6, -5) and of the
    classes, distinct day sums in a class, the number of tick orbits in a class.

## D. Sources (expected before searching)
14. The sorting is the Z-grading of e8 by the node of the Dynkin diagram whose removal leaves A7 (the gl(8)
    grading, pieces Lambda^k of the eight: 8, 28, 56, 64, 56, 28, 8), a coarsening of e8 = sl(9) + Lambda^3 +
    Lambda^6 (80 + 84 + 84). Expected citable: Cremmer and Julia 1979 (SL(8) and the 28 + 70 belong to E7, so
    not that one); the E8 literature of eleven-dimensional supergravity reduced to three dimensions
    (Koepsell, Nicolai, Samtleben about 2000; Cremmer, Julia, Lu, Pope 1997), and Vinberg and Elashvili 1978
    on trivectors of a nine-dimensional space for 80 + 84 + 84. From memory; to be opened.
15. The series 2, 6, 14, 28, 50, 82, 126, 184 is, from memory, n (n^2 + 5) / 3, known in the OEIS under the
    name of Haxel's guess for the magic numbers, and the Wikipedia article on magic numbers gives a binomial
    form. If so the series is NOT ours; what would be ours is only its reading on places in E8.
16. Standard expectation after 126 (from memory): N = 184 for neutrons; for protons Z = 114 (older
    macroscopic-microscopic), 120 or 126 (self-consistent mean-field models). To be sourced.
