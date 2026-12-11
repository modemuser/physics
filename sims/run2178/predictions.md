# run2178: predictions, written BEFORE run.py (9 Dec 2026)

Tested: our picture ('a chain ... turned around and collapsed into one ball ... from an addition to a
multiplication') in the coordinator's exact form: the member of a chain on level m is W^m of the member on level 0
(W = the finite part of the tick), so a chain read on one level is a segment of a tick orbit; position m is read by
the clocks as (m mod 2, m mod 3, m mod 5). Why: every pair count on unwound sets failed to know 5 and 8 (CRY-1926,
CRY-1927, CRY-1929); a wound chain is the one construction not yet tried.

Searched first: registry.py find / seen.py on 'tick orbit cluster', 'wound chain', 'orbit segment' (0 records, 0
lines each), 'autocorrelation tick' (0), 'coil' (35 records: CRY-004, CRY-020, CRY-034, BOT-404: the days' ticking
as the coil; none on a cluster as an orbit segment), 'Chinese remainder' (4: BOT-136, WAL-151, CRY-1556, CRY-1641:
one root's thirty bits as steady + periods 2, 3, 5; t0 mod 2, 3, 5 in Lean), 'Dirichlet kernel' (CRY-704 only, the
day's volume). On file and built on: CRY-1910 (B = Pi_1 + 15 Pi_2 + 10 Pi_3 + 6 Pi_5), CRY-1925 (the tick on
nucleon roots = 5-cycle of places times kind exchange), CRY-1929 (chains of COPIES of one linked pair).
Nothing on file on W^m a as the member on level m, or on |sum_{m<k} W^m a|^2.

By hand before the run (from run 2169's table: a nucleon root has squared parts 3/10, 1/2, 0, 6/5 on the rings of
1, 2, 3, 5, the last split (3/5 +- 1/sqrt5); a place 6/5, 0, 0, 4/5):

P1. Orbits: nucleon roots 2 orbits of 10 (kinds alternate; W^5 = the slot twin, a - c or a + c), places one orbit
    of 5, movers 4 orbits of 5, changer W c = -c (2 with its opposite). A linked deuteron's orbit: 5 or 10 pairs,
    places stepping round the ring.
P2. Autocorrelation of a nucleon root, m = 0..9: one orbit (2, -1, 1, 0, 0, 1, 0, 0, 1, -1), the other
    (2, 0, 0, -1, 1, 1, 1, -1, 0, 0) (the two exchanged by sqrt5 -> -sqrt5, i.e. by step 3). So on ONE orbit
    consecutive members are a linked deuteron (a + W a = a place); on the other, members 3 apart.
P3. Closed form, exact:  |S_k|^2 = |sum_{m<k} W^m a|^2
      = k^2 |a_1|^2 + [k odd] |a_2|^2 + D_3(k) |a_3|^2 + D_5,1(k) |a_5+|^2 + D_5,2(k) |a_5-|^2,
      D_p,j(k) = sin^2(pi j k / p) / sin^2(pi j / p)   (D_3 = 0,1,1;  D_5,1 = 0,1,phi^2,phi^2,1;  D_5,2 = 0,1,phi^-2,phi^-2,1).
    Nucleon root: |S_k|^2 = (3/10) k^2 + (1/2)[k odd] + O_5(k), O_5 = 0, 6/5, 9/5 -+ 1, 9/5 -+ 1, 6/5 (k mod 5);
    NO period-3 term (nucleon roots are colourless): the nucleon chain sees Z/10 = Z/2 x Z/5, not Z/30.
    EX - LK = (|S_k|^2 - 2k)/2 on the good orbit: 0, -1, -1, -1, -1, 0, 1, 2, 4, 5 for k = 1..10.
    <W^d a, b> is additively separable on Z/2 x Z/3 x Z/5 for all 240 x 240 pairs.
P4. Closures: the chain of single nucleon roots closes on itself at k = 10 (Z = N = 5, A = 10), the chain of
    linked deuterons or of closed fours at 5 units (A = 10; A = 20 = all 20 nucleon roots if the five fours are
    disjoint). The kernels vanish at k = 2, 5, 10 (and 3, 6, 15, 30 for roots with a colour part): A = 2, 5, 10,
    20: against the magic 2, 8, 20, 28, 50 only 2 and 20 (and 20 is just 'all nucleon roots', CRY-1929's capacity);
    against 4, 12, 16: nothing. A zero of the period-5 kernel at k = 5 is a CLOSURE at five, the opposite of
    'nothing gained at five'.
P5. Item 5: **No.** The pair count along a wound chain is (3/20) k^2 - k + bounded: after the deuteron every
    increment is 0 or positive; no notch at 4, no gain at 6, 7, nothing special at 8. Sign pattern against the
    measured steps: at most chance. Scores over the 27 nuclides not above run 2174's R12 (20) and probably below
    the baseline for step-1 chains (only |N - Z| <= 1 is reached).
    With the day's overlap X = sum G^2 - 15 A instead: every step bound (negative increments) up to k = 10, a zero
    step near k = 9; no notch at 5 or 8 either.
P6. Fold at E12: positions x_i = f_i - T/4 (Euclidean on the sum-zero plane of the four links). The ten members
    of an orbit lie on a bounded set (a closed curve, period 10), so the rms radius of C_k saturates by k = 5..10
    and does not follow A^(1/3). Expect order dependence in the positions (frames depended on order in run 2169).
    k = 4 a regular tetrahedron: not expected.
P7. Order of reflections: orbit lengths, autocorrelations, closed form, closures the same in the literal order.
Guesses marked as guesses: P6 throughout; in P5 the X sequence.
