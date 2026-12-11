# run2178: a chain up the stack wound by the tick: orbit segments as nuclei, the closed form over the clocks, the fold at E12 (9 Dec 2026)

A subagent's run to a brief (9 Dec: 'a chain ... turned around and collapsed into one ball ... from an
addition to a multiplication'). `predictions.md` (closed before `run.py` was written), `run.py` (2 s;
`PYTHONPATH=. .venv/bin/python sims/run2178/run.py > sims/run2178/out.txt`), `out.txt` (about 610 lines; the
score lines are long), `results.json`, `err.txt` (empty), `draft_record.json` (a list of two drafts).
Nothing outside `sims/run2178/` touched; nothing filed; no git; nothing fetched (run 2174's `results.json` and the
ground-state table only read). 31 checks, none failing.
Labels: the tick's frame (CRY-1885), five places, 20 nucleon roots. BOTH orders of the reflections (core's standard
and the literal one): everything is the same in both EXCEPT the positions at E12 (section 4). Exact integers,
Fractions and pairs x + y sqrt5; floats only in the GUIDE.

    W = finite part of the tick (order 30);  member on level m = W^m a;   C_k = {a, W a, .., W^(k-1) a}
    S_k = sum_{m<k} W^m a;   |S|^2 = 2A + 2(EX - LK);   day's overlap X = sum_t G_t^2 - 15 A   (CRY-1910)

## Searched first
`registry.py find` and `seen.py`: 'tick orbit cluster', 'wound chain', 'orbit segment', 'autocorrelation tick' (0
records, 0 lines each); 'coil' (35 records: CRY-004, CRY-020, CRY-034, BOT-404: the days' ticking as the coil; none
on a cluster as an orbit segment); 'Chinese remainder' (BOT-136, WAL-151, CRY-1556, CRY-1641: ONE root's thirty bits
as steady + periods 2, 3, 5); 'Dirichlet kernel' (CRY-704 only). Built on CRY-1910, CRY-1925, CRY-1929.

## STRUCTURE
**1. Orbits.** All 240 roots: orbit lengths 2 (1 orbit), 3 (2), 5 (6), 6 (2), 10 (4), 15 (6), 30 (2).
- Nucleon roots: two orbits of 10. Every tick exchanges the kind and carries the slot by the places' 5-cycle;
  W^5 a = the slot twin. Orbit B = the ten roots whose slot is two NON-neighbouring places of the ring
  (n24 -> p03 -> n14 -> p02 -> n13 -> p24 -> ..), orbit A = slots of two neighbouring places (n34 -> p04 -> n01 -> ..).
- Places one orbit of 5; movers 4 orbits of 5; changer W c = -c.
- Squared parts on the rings of 1, 2, 3, 5 (the last split in its two lines):
      nucleon root  3/10, 1/2, 0, 3/5 -+ 1/sqrt5, 3/5 +- 1/sqrt5      place 6/5, 0, 0, 2/5, 2/5
      mover 0, 0, 0, 1 -+ 1/sqrt5, 1 +- 1/sqrt5                        changer 0, 2, 0, 0, 0
  A nucleon root has NO period-3 part (colourless): its chain is read by Z/10 = Z/2 x Z/5, not Z/30.
  All three clocks: 60 roots (parts 1/30, 1/2, 2/3, 4/5); a colour part: 168 roots.
- Autocorrelation c(m) = <W^m a, a>, m = 0..9: orbit B (2, -1, 1, 0, 0, 1, 0, 0, 1, -1), orbit A
  (2, 0, 0, -1, 1, 1, 1, -1, 0, 0) (B at step 3 is A: sqrt5 -> -sqrt5). So on orbit B **every neighbouring pair is a
  linked deuteron, a + W a = a place** (h1, h2, h3, h4, h0, ..); on orbit A members three ticks apart are.
- The 30 linked deuterons {p, n}: D_m = W^m{p, n} returns at m = 10, its place steps round the ring once in five.
  10 are neighbours on orbit B (D_1 shares a member with D_0), 10 lie on orbit A (three apart), 10 take one of each.

**3. Addition to multiplication (the closed form).** For all 240 x 240 pairs <W^m a, W^m' b> depends on d = m - m'
only and is a SUM of a function of d mod 2, one of d mod 3, one of d mod 5 (checked exactly). For one root

    <W^m a, a> = |a_1|^2 + (-1)^m |a_2|^2 + cos(2 pi m/3) |a_3|^2 + cos(2 pi m/5) |a_5+|^2 + cos(4 pi m/5) |a_5-|^2
    |S_k|^2 = k^2 |a_1|^2 + D_2(k) |a_2|^2 + D_3(k) |a_3|^2 + D_5,1(k) |a_5+|^2 + D_5,2(k) |a_5-|^2,
    D_p,j(k) = sin^2(pi j k/p) / sin^2(pi j/p):  D_2 = [k odd];  D_3 = 0, 1, 1;
    D_5,1 = 0, 1, phi^2, phi^2, 1;   D_5,2 = 0, 1, phi^-2, phi^-2, 1          (k mod p; all 240 roots, k = 0..30, exact)

  Nucleon root (rational, period 10):
    |S_k|^2 = (3/10) k^2 + (1/2)[k odd] + O_5(k),   O_5 = 0, 6/5, 4/5, 4/5, 6/5 (orbit B);  0, 6/5, 14/5, 14/5, 6/5 (A)
    EX - LK = (3/20) k^2 - k + (1/4)[k odd] + O_5(k)/2  =  0, -1, -1, -1, -1, 0, 1, 2, 4, 5   (B, k = 1..10)
                                                            0,  0,  0, -1, -1, 0, 2, 3, 4, 5   (A)
    X       = (3/10) k^2 - 15 k + (15/2)[k odd] + 6 O_5(k) = 0, -24, -30, -48, -60, -72, -78, -96, -96, -120   (B)
  Place: |S_k|^2 = (6/5) k^2 + (0, 4/5, 6/5, 6/5, 4/5) = 2, 6, 12, 20, 30 (= k^2 + k for k <= 5).
- The chain's own closures (oscillating part zero, S_k = k a_1): nucleon root k = 10, 20, 30; place and mover
  k = 5, 10, ..; changer every even k; a root with all three clocks only k = 30. Kernel zeros: clock 2 at even k,
  clock 3 at 3 | k, clock 5 at 5 | k. In A for nucleon chains: 10 (Z = N = 5), 20 (all twenty nucleon roots).
- The fixed part is what grows: (3/20) k^2 - k has its least value at k = 10/3; everything else is bounded
  (within 1/4 + 7/5). a_1 is the direction of s5 (the count Y of CRY-1885): the k^2 term is 6 Y^2-like, repulsive.

**2. Wound chains as clusters** (units: 20 roots, 30 linked deuterons, 60 tritons/He-3 with two links, 30 closed
fours; steps W^j, j = 1, 2, 3, 5, 6, 10, 15, and every alternating pair (j1, j2); a chain stops when the next
image meets it; 2268 distinct clusters in all):
- Single roots by W (or W^3): capacity 10, A = 10, Z = N = 5, then closed. (Z,N) = (1,0) (1,1) (2,1) (2,2) (3,2) ..
  Orbit B: LK 0,1,2,3,4,5,6,7,8,10; EX 0,0,1,2,3,5,7,9,12,15; increments of EX - LK: 0, -1, 0, 0, 0, +1, +1, +1, +2, +1.
  Orbit A: increments 0, 0, 0, -1, 0, +1, +2, +1, +1, +1. By W^2 or W^6: five of ONE kind, only exchange pairs
  (EX - LK 0, 0, 1, 3, 5 or 0, 1, 2, 3, 5). By W^5, W^15: the slot twins (+1). By W^10: the root alone.
- **No closed four lies on one tick orbit** (the 30 closed fours have (A, B) members (2,2), (3,1), (1,3), ten each);
  the ten members of an orbit hold no closed four and no one-block set beyond k = 1 (B) or 3 (A).
- Linked deuterons by W^2: 5 units, A = 10, closed; EX - LK = k(k-3)/2 = -1, -1, 0, 2, 5 (|S|^2 = k^2 + k: the places).
  By W: the B-neighbours meet at once; the A ones reach 3 units (A = 6); the mixed ones run 10 units to A = 20
  = all twenty roots, closed: -1, -1, 0, 2, 5, 10, 16, 23, 31, 40; closed fours inside: 0,0,0,0,0,0,3,8,18,30.
- Closed fours by W: 1, 2 or 3 units (ten fours each), then the next image MEETS the chain (1 or 2 members of 4):
  a chain of closed fours never closes. EX - LK = 2k(k-1) = 0, 4, 12. Largest: three fours, A = 12, Z = N = 6.
  By W^5: a four and its twin at the same place, A = 8, EX - LK = +8, closed. W carries fours to fours (orbits of 10).
- Tritons by W: 1 or 3 units (A = 9), -1, 0, 4.
- Alternating steps reach more (Z, N) but no value below -1 at any A (least EX - LK by A over all 2268 clusters:
  0, -1, -1, -1, -1, 0, 1, 2, 4, 5 for A = 1..10; 10, 16, 23, 31, 40 for A = 12, 14, 16, 18, 20).
- On higher levels (copies after k = 10, by the closed form): increments are never negative (null pair 0: +1, 0, +1, +1,
  +1, +2, +2, +2, +3, +2 for A = 11..20; null pair 2: two more each).

**4. The fold at E12** (positions x_i = f_i - T/4 from physics.frame; ORDER DEPENDENT: different in the two orders):
- Not a helix, not a ring, not a ball of growing size. Standard order, orbit B: three members (p14, n02, p13) and
  two places (h3, h4) have the uniform frame and sit at x = 0; neighbours' step^2 = 12, 13, 16, 16, 13, 12, 5, 0, 0, 5;
  the ten span three dimensions (literal order: two). The five places are not a regular ring (step^2 5, 5, 5, 0, 5).
- k = 4: never a regular tetrahedron (2 to 5 distinct distances), for chains and for closed fours.
- rms radius^2 of C_k (mean over starts, standard order, orbit B): 0, 2.30, 2.49, 2.73, 2.80, 2.79, 2.78, 2.81,
  2.81, 2.84: flat from k = 2. Log-log slope 0.06 (literal 0.04).

## GUIDE: against run 2174's measured table (nothing fitted)
- Increments along orbit B then orbit A, A = 2..20, against the measured step B(C_k) - B(C_(k-1)):
  D(EX - LK) < 0 only at A = 2: bound-or-not 4 of 19, sign of the measured step 3 of 19, rank correlation -0.16.
  D(X): -24, -6, -18, -12, -12, -6, -18, 0, -24 (A = 2..10), then +6, -6, 0, -24, -6, -6, +12, -12, -6, -18: sign
  of the measured step 15 of 19, bound-or-not 14 of 19, rank correlation +0.41 (+0.45 to A = 10); the baseline
  'every step bound' has 17 and 16 of 19. D(X) is zero at A = 9 (measured: B-9 unbound, Be-9 1.66 MeV) and is
  odd-even staggered by the clock of two, but A = 5 gets -12 and A = 8 gets -18.
- Scores, class (unbound / one / some) with run 2174's scoring, states = distinct values of the family's clusters
  below the least sum over two fragments:
      family (all windings of)        A <= 8 (27)        A <= 16 (73)
      roots, W only, EX - LK              17                 33
      roots, W only, X                    16                 32
      deuterons, EX - LK or X             17                 33
      closed fours, EX - LK / X          16 / 17           32 / 33
      everything, EX - LK / X            17 / 16           33 / 32
      baseline 'nothing bound'            16                 32
      baseline 'exactly one state'        10                 19
      run 2174's R12 (one level)          20                  -
  With EX - LK the ONLY bound nuclide is the deuteron (t, He-3, He-4 sit exactly at threshold -1): misses H-3, He-3,
  He-4, He-6, Li-6, Li-7, Be-7, He-8, Li-8, B-8 and everything bound above. With X: H-2 gets two values, He-4 is not
  below 2 d (-48 = -48), He-5 and Li-5 are bound (-60 < -48), the rest unbound. Full miss lists in `out.txt`.
- Closures against the known numbers (a comparison, marked): the chain closes at A = 10 and 20 (and its kernels
  vanish at k = 2, 5, 10). Magic 2, 8, 20, 28, 50: 2 and 20 only, and 20 is the count of nucleon roots (on file).
  Alpha nuclei 4, 12, 16: nothing closes there; the chain of closed fours stops at three fours (A = 12) with
  EX - LK = +12, not a binding.
- Radii: flat against measured 1.68 (He-4) .. 2.59 (Li-6) .. 2.43 (B-10): rank correlation 0.0 on five nuclides.

## The one question, plainly
**No.** Winding the chain by the tick does not make five and eight special and does not bind 4, 6, 7, 12, 16.
The wound chain's pair count is (3/20) k^2 - k plus a bounded ripple of period 10: one binding step (the deuteron),
three flat steps (A = 3, 4, 5), then it rises for good. Its own closures are k = 10 (boron-10's counts) and 20.
What the winding does give: the chain becomes a finite set (capacity 10 per orbit, 20 in all) instead of
CRY-1929's endless copies, and its pair count is exactly a sum over the clocks.

## READING (kept apart)
Our sentence holds as structure in this sense: position m on the chain (an addition) is read only through
(m mod 2, m mod 5) for nucleons, the kind and the place on the ring, and every pair count is a sum of one term per
clock. 'Collapsed into a ball' holds as a finite set of ten, not as a shape at E12. The agent's reading of why it
still does not know 5 or 8: a pair sum along one orbit is a quadratic in k plus a ripple, and the quadratic comes
from the part of a nucleon root that the tick does not move (a_1, the count Y); a shell would need a term that
is negative and saturates, and the fixed part is positive and grows. Shape worth a look: the day's overlap X
(weights 1, 15, 10, 6) turns the clock of two into an odd-even staggering of the steps, the one feature here that
resembles the measured steps; a guide only, post hoc.

## Predictions: held and FAILED
Held: P1 (orbits), P2 (both autocorrelations, digit for digit), P3 (closed form; O_5 of orbit B; no period-3 term;
separability), P4 for roots and for deuterons by W^2, P5 ('No'; the X sequence with its zero step at k = 9), P6
(radius saturates; order dependence; no tetrahedron), P7 (all but the fold the same in both orders).
**FAILED**: (1) P4 'five closed fours, disjoint, A = 20': a chain of closed fours never closes; it meets itself
after 1, 2 or 3 fours. (2) P5 'probably below the baseline': 17 of 27, above 'exactly one state' (10) and one above
'nothing bound' (16); the comparison I had in mind was the wrong baseline. (3) P4 gave one behaviour for deuterons
by W; there are three (1, 3, 10 units).
Not predicted: no closed four on one tick orbit; orbit B = non-neighbouring slots; uniform frames at x = 0;
He-4 exactly at threshold in X (-48 = 2 x -24).

## Slips
- First pass: 'closed four' taken as any 2 + 2 with sum 2h (105 sets); corrected to all products 0 (30, as
  CRY-1873 / run 2169) and rerun whole. 'Triton' first asked for no exchange pair (0 sets); two links force one
  exchange pair (|S|^2 = 4); corrected. A stray family key removed. No number above comes from the first pass.
- A crash on an empty sum (k = 0) fixed before any output was read.

## Limits
- Sums over pairs only (EX - LK and X); the winding was the new thing, not the count.
- Units and steps as the brief lists; alternating steps in pairs only; chains stop at the first meeting.
- Section 4 depends on the order of reflections and uses frames added per member (CRY-1738's by-hand rule is not
  used: members are placed one by one).
- A = 11..20: the second orbit wound after the first (one sequence for all ten starts) or copies by the closed form.
- Measured side as run 2174 (its limits apply). Rank correlations on 9 and 19 rows. No hostile read.

## New relative to which record
CRY-1929: chains were COPIES of one linked pair up the levels (no shell, no end). New: the member on level m taken
as W^m a: the chain is a tick-orbit segment, finite (10, 20), with every neighbouring pair on orbit B a linked
deuteron at successive places; its pair count in closed form; still no notch.
CRY-1910: B(a, b) weighted 1, 15, 10, 6 over the whole day. New: the LAGGED products <W^m a, b> split over the
clocks, the parts of each class of root on the five lines, the Dirichlet-kernel form of |S_k|^2 and of X along a chain.
CRY-1925: the tick as 5-cycle times kind exchange. New: its two orbits of ten named (neighbouring and
non-neighbouring slots), autocorrelations, and that no closed four lies on one orbit.

Next computation: the two orbits wound TOGETHER with a relative phase s (member pairs W^m a, W^(m+s) b, a on orbit
A, b on B): the cross term <W^d a, b> has sine parts; which s puts a closed four at every fourth step.
