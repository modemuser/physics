# Run 2724: meetings from the holon: annihilation, pair creation, binding

Test-driven physics: the targets come first as tests (src/python/physics/tests/machine/test_meetings.py), seen red,
then whatever the math gives goes into the package (a new module machine.meetings; the old meeting rules of
machine.plate, machine.world, modem.places and machine.holons are not edited: a new rule stands beside the old). No
scripts here; the tests are the run.

The owner, 16 Dec, after the CPT sweep (run 2720): "annihilation and fusion are put-ins, and we have the wrong put-ins,
obviously. Merging is the same mechanism ... why do we have to put in something for these rules? The math should just
check out." So: the meeting is not to be put in; it must follow from what a holon (one E8, one pixel) does when two
chronons pass through it on one tick.

## Searched first

The coordinator's search (brief; registry.py find and seen.py, two sets of words: `annihilation light pair`, `meeting
rule fusion reversible`): no record on annihilation into two lights, on the event of two as a derived meeting, or on
Breit-Wheeler. Nearest: MAT-077 (a body is chronons that keep meeting), CRY-150 (antimatter pairing in E8), CRY-666
(pair rates on the walk, antisymmetry put in), CRY-1821 (annihilation of a resting pair to light without a hidden root:
question), CRY-1824 (a resting pair reaches the light pair in two sum-keeping reflections and never in one; no
reversible assignment of the 63 resting pairs to pure pairs with one root a chronon), CRY-1832 (the ninth reflection's
root made where two chronons combine), COS-122, CRY-647, CRY-1131.
Mine: `registry.py find merge places fusion one point`: nothing on the merge as fusion.
Read whole: runs 2719 (CRY-NEW-513: passing at the boundary forced, v0 = theta + w^-1 theta), 2720 (CRY-NEW-514: the
sweep; five CPT breaks), 2722 (the light meeting reads _SIGN only on sigma = 0 roots), 2723 (the clock is t mod 60);
machine.plate (the meetings 'light', 'fuse', 'pass', BothWaysPlate), machine.world (annihilate, fuse), machine.reflect
(hand-overs; E = E_even + E_odd, the seesaw's momentum E_even - E_odd), modem.places (the merge), modem.momentum (the
move on the links, E(c) and p(c)).

What is new relative to them: CRY-1824 counted reflections and assignments for the resting pairs; here every pair map
on two roots meeting on one holon is asked for the four conditions of the brief at once (built from W(E8) and the tick,
its own inverse, a + b kept, local), against the established targets of annihilation (Dirac 1930), pair creation by
two lights (Breit and Wheeler 1934; STAR 2021) and the photodisintegration of a bound pair (Chadwick and Goldhaber
1934), and the merge of places is set beside fusion.

## The setting

    one tick on the plate:  (x, alpha) -> (x + g(alpha) e_(t mod 4), w alpha),   g(alpha) = <w alpha, theta>,
    then two chronons alone on one pixel meet:  M_t : (a, b) -> (a', b').
    Conditions (brief, part 4): (i) built from W(E8) and the tick (no table, no listing order); (ii) its own inverse
    (or reversed by Theta); (iii) a' + b' = a + b; (iv) reads only a, b and t mod 60.
    Momentum (the package's measures): the move of a chronon on the four links over a window, sum of its hops, is
    LINEAR in its root (modem.momentum.move, c = M_w a; machine.plate.D60); so the move of a pair is the move of a + b
    and (iii) keeps it exactly. The seesaw (machine.reflect.sides, E = E_even + E_odd, momentum E_even - E_odd) is
    quadratic.

## Predictions (by hand, written before any computation of this run)

1. Momentum. The move over a period of sixty ticks is sigma(a) d with d one vector on the links (the hop's sum over a
   residue class of t mod 4 projects onto w's eigenvalue -1, whose eigenvector is u2), so at rest = sigma 0, light =
   sigma +-2 at twice the speed of sigma +-1, and every map with (iii) keeps the pair's momentum. (e, -e) at rest has
   total move 0; (u2, -u2) is two lights back to back, total move 0: the target's momentum is no obstacle.
2. The obstacle is counting (pigeonhole). (ii) makes M_t a bijection of ordered root pairs; (iii) makes it a bijection
   of each fibre a + b = s; on the fibre s = 0 (the 240 opposite ordered pairs) the light states are two, (u2, -u2)
   and (-u2, u2). So at one tick phase at most ONE unordered opposite pair besides the light's own goes to the light
   pair, and two lights make back at most that one pair. The electron has more than one root (predicted: its roots at
   rest are several, of the 63 resting pairs), so "every e e+ meeting gives two lights" is out of reach for EVERY pair
   map on two roots. Targets 1 and 2 stay expected failures; the kill is (ii) with (iii), not (i).
3. With (i) read strictly (the rule the same at every tick in the tick's own frame, M_t = w^t M_0 w^-t, so it reads t
   only through the frame), the preimage of the light pair is w-invariant, and the only w-invariant opposite pair is
   the light's own (w u2 = -u2; no other root has w a = +-a): NO pair at all annihilates. Allowing the hop's theta (the
   bits at the boundary), one pair per tick can be named from the tick alone: the boundary root v0 = theta + w^-1 theta
   has sigma(v0) = sigma(theta) - sigma(theta) = 0, a resting root (run 2719: a d-quark root), and
   g = s_(x - u2) s_(v0 - x), x the one of theta, -w^-1 theta with sigma(x) = +1, sends v0 to u2 (two commuting
   reflections, CRY-1824's "two and never one"). So the one annihilation the tick names is a d d-bar pair, not e e+.
4. The single-reflection family M_v(a, b) = (s_v a, s_v b) on <a, v> = -<b, v> = +-1, for all 120 mirrors v and every
   phase: each keeps a + b and is an involution (ii, iii, iv); on (e, -e) it gives (s_v e, -s_v e), never light for a
   resting e (sigma(s_v e) = -<e, v> <v, u2>, |.| <= 1 ... precisely sigma(s_v e) = sigma(e) - <e, v> sigma(v) is +-1 or 0);
   on (u2, -u2) it gives (s_v u2, -s_v u2) with sigma = 2 - <u2, v>^2 in {2, 1}: two lights stay light or become a
   sigma +-1 pair, never a resting pair. (i) and CPT: by run 2719, Theta keeps M_v only if c0 v = +-v; predicted the
   +-c0-fixed mirrors are few (v0 among them). Tick powers (a, b) -> (w^k a, w^k b) keep a + b only on s = 0 (or
   w^k s = s, k = 0 mod 30): they turn (e, -e) along e's ring, never to light.
5. Binding, target 3. With (iii) a pair alone keeps a + b, so its energy cannot be raised by the pair map: "split when
   given its binding energy" needs a third chronon (a light) on the pixel, which a pair map does not read. Every pair
   map candidate: expected failure. The package's 'fuse': bound for ever, never split by light (a fused pair given a
   light does not split): expected failure. 'fuse_both' (run 2719): splits by itself when alone on the partner's
   pixel (hydrogen splits at tick 2 with no light given): not bound: expected failure. A bound pair under the
   passing maps: predicted that a (p, e) pair placed on one pixel parts within a few ticks (their hops differ unless
   g(w^t p) = g(w^t e) for all t).
6. The merge of places (modem.places) and fusion are one mechanism: both replace the pair's two moves by one move of
   a + b, the map Pi(a, b) = (a + b, 0) on the pair's moves (a place moves by its summed root; a fused chronon carries
   a + b and the other is hidden), restricted to (a + b = 0: the world's annihilate), (a + b a root of one wave: fuse),
   (any: the merge). Pi is a projection, Pi^2 = Pi, its kernel the opposite pairs: not injective, so no reversal exists
   (condition (ii) kills all three at once, and they are the same three CPT breaks of run 2720 save passing and the
   headings). Predicted: a test that the merge's move of the merged place equals the move of the fused root, tick by
   tick, for a fusing pair.
7. So: none of the candidates does all of 1 to 3; the targets stay expected failures; the report names (ii) with (iii)
   (pigeonhole) as what kills annihilation and pair creation for e e+ for every pair map, and the missing third reader
   as what kills binding with a threshold. What the light pair lacks is room: it has one state where the 63 resting
   pairs have 63, which is the hidden root's work in 'light' (a put-in carrying the missing information).

## Results (computed, exact integers; tests/machine/test_meetings.py: 11 ok, 4 expected failures, about 7 s)

Red first: the module failed at import (no machine.meetings) before the package code was written. Package: a new module
machine.meetings (the candidates M_h and their checks, a few-chronon plate run with the plate's hop and rule, the
fusion runs for target 3, the_meeting). Additive elsewhere: one line in tests/run_all.py (the module is run by the
suite). The view across machine and modem (the merge) lives in the test module (machine may not import modem). No
Setting added or read. The old meeting rules (plate, world, places, holons) are not edited.

The candidates, M_h (a, b) = (h a, h b) where h (a + b) = a + b, else (a, b) (keeps a + b, reads two roots, a bijection;
M_h^-1 = M_(h^-1), c0 M_h c0 = M_(c0 h c0)):

    family        h                                   number   CPT whole (ii)                       admissible
    mirror        s_v                                 120      involution; kept by Theta iff c0 v = +-v      8
    two mirrors   s_p s_q, <p, q> = 0                 3780     involution; kept iff c0 h c0 = h             52
    tick power    w^k, k = 1..29                      29       reversed: c0 w^k c0 = w^-k                   29
    reversed      +-c0 c', c' = 1, s_v, s_p s_q       7802     reversed: c0 (c0 c') c0 = (c0 c')^-1        7802
                                                      11731                                               7891

1. Momentum: the move over sixty ticks (plate.D60, the package's sum of hops) is linear in the root,
       D60 a = f(a) (1, 1, 1, 1) + sigma(a) d / 2,     d = D60 u2 = (-15, 15, -15, 15) from link 0,
   a time part along the day sum's direction (w has eigenvalue 1 as well as -1) and a space part along sigma. The
   electron's five roots are one ring of five under the tick, all sigma 0: at rest. (u2, -u2) moves back to back, total
   0, as does every opposite pair. Every candidate keeps the move (iii).
2. Pigeonhole: every candidate sends exactly one unordered opposite pair to the light pair, h^-1 (u2, -u2) (light's
   own for the tick powers). Of the electron's five roots at most one: 60 two-mirror candidates (none kept by Theta)
   and 120 reversed ones annihilate one, none more. So target 1 (every e e+ pair at rest, at every phase: the tick
   carries a chronon round the ring of five) is out of reach for every pair map with (ii) and (iii). The plate's 'light'
   reaches it with its hidden root: 63 resting pairs, one light pair; the hidden root holds the difference.
3. Theta: c0 u2 = u2. An involution kept by c0 and C sends (u2, -u2) to (a, -a) with c0 a = a. The c0-fixed roots are
   light, a gluon root, ring 14 and ring 23 (8 roots); the Theta-kept involutions make light (8 mirrors, 40 two-mirror),
   a gluon pair (4), ring 23 (4), ring 14 (4); no electron. Reversed by Theta (c0 M c0 = M^-1) the partner of light may
   also be c0-NEGATED: the c0-negated roots are e 0, u 0, d 14, d 23 and their conjugates (v0 = theta + w^-1 theta,
   'd 23', is one). Over the 7891 admissible: two lights make a pair that annihilates back for gluon 28, ring 23 28,
   ring 14 28, e 0 24, u 0 24, d 14 24, d 23 24 candidates.
   The electron: 24 candidates, h = +-c0 s_p s_q (12 for each sign) with s_p s_q u2 = +-e0, e0 the one root named e
   that c0 negates ('e 0' at tick 0), run
       (u2, -u2) -> (+-e0, -+e0) -> (-u2, u2) -> (-+e0, +-e0) -> (u2, -u2),     M^4 = 1 on the cycle, M^2 != 1,
   alike on these four states, different on the others. Breit-Wheeler and annihilation back, CPT whole, the sum and the
   move kept: TARGET 2 REACHED (for one electron root of five; at every phase, in the frame of the meeting). Not
   forced: the partner is one of seven kinds and, for the electron, one of 24 meetings: choices, put-ins by rule 2.
4. One mirror: from a resting root sigma(s_v e) in {0, +-1}, never light (CRY-1824); two lights under one mirror stay
   light or become a sigma +-1 pair (Q, Qbar, X, L, Lbar), never at rest.
5. Energy (the 511 keV line): E(light) = 30 (15 + 15), E(e) = 6 (3 + 3) in the package's energy (reflect.sides). Two
   lights carry 60 where the pair brought 12, whatever the meeting: expected failure.
6. Binding (target 3): 'fuse': hydrogen (Lbar 23, L 24) fused at tick 1 stays fused all day; a light landing on the
   fused chronon's pixel at tick 3 meets it and passes (product not -1): never split, never absorbed. 'fuse_both':
   splits at tick 2 with no light given. Under all 7891 admissible pair maps: of the 60 hydrogen placements 12 share a
   pixel after the first hop (the meeting comes after the hop, so 48 part before any meeting acts), and none stays past
   its third tick: nothing binds. Expected failure.
7. The heart: no candidate does targets 1 to 3 (the_meeting raises): killed by pigeonhole (target 1) for all; the
   involutions not kept by Theta by (ii); target 3 for all. Expected failure.
8. The merge (target 5): the merged place (world 'annihilate': nothing happens in the world), the same place when the
   world fuses the two ('fuse'), and one place with the root a + b move alike for 30 ticks (pair (0, 160), sum 11, a
   pure root); a second pair with the same sum ((1, 159)) merging at the same point has the same future. One map
       Pi (a, b) = (a + b, nothing)
   on the pair's moves, restricted to a + b = 0 (the world's annihilate), a + b a root of one wave (fuse), any (the
   merge): not injective, so none of the three has a reversal from the state. The owner's guess HELD.

Predictions against the results:
1. Momentum: space part along sigma HELD; "the move over a period is sigma(a) d": FAILED in part, a time part
   f(a) (1, 1, 1, 1) along the day sum was not predicted (w has eigenvalue 1). Back to back HELD.
2. Pigeonhole HELD; the electron's roots several (five, one ring, all at rest) HELD.
3. FAILED. "With (i) read strictly, M_t = w^t M_0 w^-t, the preimage is w-invariant" was a slip: covariance in the
   tick's frame does not make M_0 commute with w; only the meetings that commute with w (the tick powers) annihilate
   nothing but light, as computed. "The one annihilation the tick names is d d-bar, not e e+": FAILED; through c0 (the
   tick and theta) the tick names four resting pairs that light can turn into under a Theta-reversed meeting, e 0
   among them, and v0's d 23 one of the four.
4. HELD (the Theta-kept mirrors 8, v0's among them; tick powers turn e along its ring).
5. HELD: 'fuse' never split by a light, 'fuse_both' not bound, every candidate's hydrogen parts (by the third tick).
6. HELD.
7. HELD for the whole (none does 1 to 3); NOT predicted: target 2 alone is reached (by the Theta-reversed family, for
   the c0-negated electron root). The expected-failure mark first written on target 2 ("by Theta ... never the
   electron") raised TargetReached and was removed; its reason was the failed prediction.

## Slips

1. The target tests first ran over every candidate, (ii) read as "an involution or reversed"; an involution not kept
   by Theta breaks CPT (run 2719), so the condition the targets name is CPT whole: they now run over
   machine.meetings.admissible (7891). Target 2 passes either way (over all candidates also by 60 two-mirror
   involutions that break T); target 1 fails either way.
2. The guard on what two lights make was first pinned with my expected counts and cycle; corrected to the computed ones
   (the cycle has two orientations, e 0 or e^c 0 first). A guard pins code, not a target.
3. The merge run first let the second pair merge where its own first root's hop put it; it merged at the same point
   only by coincidence (equal hops); it is now placed at the first pair's merge point. The first draft also compared
   the two pairs' starting points, which coincide; it compares the pairs' roots.
4. machine.meetings first imported modem.places, modem.links and nuclei.seesaws (test_sides: the machine may not read
   the modem or the nuclei); the merge view and the hydrogen list moved to the test module. Five literal 30s became
   counts.DAY and the plate size and sampling stride were marked (test_numbers).
5. Scratch scripts in the scratchpad, not kept (rule 5b).

## Limits

The candidates are linear maps of one form, M_h with h in W(E8) of four families (one or two mirrors, tick powers,
+-c0 times an involution of one or two mirrors); the pigeonhole bound (target 1) holds for EVERY pair map with (ii) and
(iii), the Theta argument (c0 a = a) for every Theta-kept involution with C; the reach of target 2 and the counts are
for these families only (three or more mirrors, and h of other orders reversed by Theta, not enumerated). The
candidates read no phase (fixed in the frame of the meeting); a rule fixed in the tick-0 frame is the same up to
conjugation by w^t. Binding: hydrogen of nuclei.seesaws only (the package's 'e' and the hydrogen's L roots differ in
name); the light arrives at tick 3 from one direction; no energy threshold could be posed (light has one energy on the
plate). Labels of reading A. No Lean.

# Second section: a chronon is thirty bits (the coordinator, 16 Dec, from the owner's picture)

"A 30-bit chronon traversing the holon net." The pigeonhole above says a reversible sum-keeping map on single roots
sends one opposite pair to light, and the plate's 'light' works only through a hidden root carrying the 63-to-1
information. Question: do a chronon's own thirty bits carry it?

## Setting

    word(a) = (b_0, ..., b_29),   b_s = <w^(s+1) a, theta>   (the bits it hops on from the present tick; plate.HOP, BIT)
    the clock: t mod 60 (run 2723), shared by every chronon (one tick per tick).
    w on E8 splits into its clocks (modem.places' docstring): steady (eigenvalue 1, the day sum), period 2 (u2),
    period 3, period 5: E8 = V_1 + V_2 + V_3 + V_5, dimensions 1 + 1 + 2 + 4 (predicted).

## Predictions (by hand, written before any computation of this section)

1. The word is a linear image of the root, a -> M a with M the 30 x 8 matrix of rows <w^(s+1) ., theta>. theta has a
   part in every clock (it is the highest root; no clock's projection of it vanishes), so its orbit spans E8: M has
   rank 8, the word is injective: the 240 roots give exactly 240 words. With the phase: the word read from tick t of
   a chronon whose root at tick 0 was a0 is word(w^t a0), so 240 roots x 60 phases give the same 240 words (a phase
   is a rotation of the word, i.e. another root of the same ring). The light pair's orbit holds 2 words, (+-1, -+1,
   ...) alternating: u2's and -u2's, each the other's shift by one tick.
2. So the pigeonhole does NOT lift: the thirty bits are the root written out; a meeting on (word, word) is a meeting
   on (root, root). Keeping the sum of the words tick by tick (every b_s) is keeping a + b (M injective); keeping only
   the day's totals is weaker: the day sum sum_s b_s reads only the steady clock (V_1), and keeping that alone keeps
   the time part of the move, not the space part (sigma, V_2) or the clocks 3 and 5. The 30 bits force (iii) as it
   was. The phase is the machine's clock, shared, so it adds no state to a chronon: a per-chronon phase would be a
   hidden register by another name (and against one tick per tick).
3. Room only off the root shell: if a chronon's state may be any vector of E8's lattice (the full hop's state, plate.
   FullHop), light may be k u2 (bits +-k alternating, an amplitude k), but every map built from W(E8) keeps the norm,
   |k u2|^2 = 2 k^2 = |e|^2 = 2 forces k = 1: the lift needs a map that is not an isometry, i.e. not built from W(E8).
   Prediction: no family of part 2 does targets 1 and 2 together; kills as before (pigeonhole; Theta for the
   involutions); target 3 killed as before, and "a light of the right energy" cannot be posed (light has one word up
   to sign, one energy).
4. Energy. reflect.sides is sum_s b_s^2 = sum_d (turns of clock d in a day) x |P_d a|^2 with the weights
   1 x 30 (steady, as P_1 a is constant), 15 (period 2), 10 (period 3), 6 (period 5)? Predicted: sum_s b_s^2 =
   30 <P_1 a, theta>^2/... I cannot get the steady weight by hand; I predict the weights by turns: E = c_1 |P_1 a|^2 +
   15 |P_2 a|^2 + 10 |P_3 a|^2 + 6 |P_5 a|^2 up to the normalisation of theta's parts. Light is all in V_2:
   |P_2 u2|^2 = 2, E = 30. The electron (ring of five, sigma 0) lies in V_1 + V_5. What gives E(e) = E(light): the
   unweighted norm, each clock counted once and not by its turns a day, |a|^2 = sum_d |P_d a|^2 = 2 for every root
   (modem.momentum.brightness): then 2 E(e) = 2 E(light) = 4, kept by every candidate, but every chronon weighs the
   same, so it cannot carry a mass. Predicted: no weighting by the clocks' periods (turns, period, 1/period) gives
   E(e) = E(light) except the unweighted one; to be computed.

## Results of the second section (computed, exact; tests/machine/test_meetings.py now 15 ok, 6 expected failures)

Red first: the five new tests failed on the missing functions (word, clock_parts, energy, ...), then machine.meetings
gained, additively at its end: CLOCKS, TURNS, word_matrix, word_rank, word_of_vector, word, light_roots_in_words,
clock_dimensions, clock_parts, day_total, energy. No Setting.

1. The thirty bits are the root written out. W (30 x 8, rows <w^(s+1) ., theta>) has rank 8: 240 roots give 240 words;
   240 roots x 60 phases give the same 240 (a phase rotates the word into another root's of the same ring). Light's
   words are two, u2's (-1, 1, -1, ...) and -u2's, each the other's shift by one tick; the roots with light's word are
   +-u2 only. The light pair's orbit holds 2 words, one unordered pair, against the electron's 5 resting pairs: the
   pigeonhole does NOT lift (expected failure test_target_the_thirty_bits_give_every_electron_pair_room_to_become_light).
2. Conservation the bits force: W is linear and injective, so keeping the two words' sum tick by tick is keeping a + b,
   (iii) as before; keeping only the day's totals keeps sum_s b_s = <S_1 a, theta> = 30 <P_1 a, theta>, the steady
   clock alone (zero on every root with no steady part): the time part of the move, not sigma nor the clocks 3 and 5.
   So a pair map on (word, word) built from W(E8) and the tick is a pair map on (root, root) and the enumeration of the
   first section stands as it is: target 1 killed by pigeonhole for every family, target 2 reached by the same 24
   Theta-reversed meetings for e 0 only, target 3 killed for all. Off the root shell (a state any vector of E8's
   lattice, as plate.FullHop's): light could be k u2 with bits +-k, but every map built from W(E8) keeps the norm,
   |k u2|^2 = 2 k^2 = |e|^2 forces k = 1: the room needs a map that is not an isometry, not one built from W(E8). The
   shared clock adds no state to a chronon: a phase of its own would be a hidden register under another name.
3. Energy. E8 = V_1 + V_2 + V_3 + V_5 of dimensions 1, 1, 2, 4, and exactly on all 240 roots
       sum_s b_s^2 = |P_1 a|^2 + 15 |P_2 a|^2 + 10 |P_3 a|^2 + 6 |P_5 a|^2,
   each clock weighted by its turns a day (30/d; the steady one once). Light lies in V_2, |P_2 u2|^2 = 2: E = 30. The
   electron lies in V_1 + V_5, |P_1 e|^2 = 6/5, |P_5 e|^2 = 4/5: E = 6/5 + 24/5 = 6. For any C-even energy the tick
   keeps, sum_d k_d |P_d a|^2, E(e) = E(light) exactly when
       6 k_1 + 4 k_5 = 10 k_2        (k_3 free).
   Turns a day: 6 against 30 (fails by the factor 5); the clock's period (30, 2, 3, 5): 40 against 4; the unweighted
   norm (each clock once, modem.momentum.brightness): 2 against 2, but then every root weighs 2: it balances the 511
   keV line by giving every chronon one energy, so it carries no mass. Light has one word up to sign and so one energy:
   Planck's lights of every energy, and with them a threshold, cannot be posed (expected failure
   test_target_lights_come_in_more_than_one_energy).

Predictions against the results: 1 HELD (rank 8, 240, 240, 2). 2 HELD. 3 HELD (no lift; the isometry argument). 4 HELD:
the weights are the turns a day, the steady clock weighted 1 (I could not say by hand; it is 1); only weightings with
6 k_1 + 4 k_5 = 10 k_2 balance, the unweighted norm the one that balances every pair; not predicted: k_3 free (the
electron and light have no period-3 part), so a one-parameter family k_1 = k_2 = k_5 balances e and light without
making every root equal.

Limits of the second section: words read from the present tick with the shared clock; a per-chronon phase or link
offset not modelled (against one tick per tick); lattice states off the root shell argued, not enumerated.
