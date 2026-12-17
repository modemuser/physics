# Run 2767: the bit of size two

The owner (16 Dec), seeing a -2 on the modem page: "We have a 30-bit ternary chronon. And now I see a -2. That is broken
physics in my understanding."

Package: `src/python/physics/modem/stack/size_two.py`; tests: `src/python/physics/tests/modem/stack/test_size_two.py`
(level 1, registered in run_all). Record: CRY-NEW-555 (section ticks-and-events).

## Searched first

`registry.py find` "bit of size two", "theta ninth reflection one link", "ternary chronon", "two bits a tick",
"highest root bit plus minus two"; `seen.py` "size two bit", "one link a step theta"; package grep "zitterbewegung".
Found and built on, not redone:
- CRY-1558 (computed): the 60 roots with a bit of size two are theta's and -theta's rings, Q and Qbar in the tick's
  labels, one such tick a day each. This run REPRODUCES it with today's dictionary (physics.math.kind).
- CRY-1557, CRY-1651, CRY-1587 (Lean): the 60 are class (E, Q) = (14, 16); read as a velocity the size-two tick is
  "a step faster than light" (interval 1 - 4 = -3); sum g^2 = Q + 3 for them.
- CRY-1136, CRY-1100: the closing root gamma and the joint (theta, gamma) histogram.
- CRY-1247: the bit's coupling to the links is the theta part of the ninth reflection.
- H-032 (tests/laws/test_established.py), CRY-894: the walk's zitterbewegung (bands at +-m, beat 2m a tick).

New relative to those: the stencil (0, -s, 2s, -s, 0); the window bounds on the line and on the links; that on the
links the jiggle does NOT cancel; the mirror level; that no read-out of E8 is ternary; the bodies the modem is sent;
the hadron labels' sums; the shares under the two alternative countings.

## Tested (targets first, seen red)

1. A chronon's tick carries at most one bit: g_t(alpha) in {-1, 0, 1} for all 240 x 30. RED, expected failure:
   60 pairs, |g| = 2, excess exactly 1, Q (30, g = -2, at w^t alpha = -theta) and Qbar (30, g = +2, at +theta).
2. One link a step, per tick, lone chronon on E12's links (Places, c -> c + g n_j): RED, expected failure: the
   same 60 ticks move 2 links; the 180 others never more than 1.
3. (the owner's proposal e, coordinator's (i)) the light-cone form over windows of k >= 2 ticks:
   - on one line (the stack's level, |g_t + ... + g_(t+k-1)| <= k): GREEN for all 240 roots, every window up to two days.
   - on the four links (sum_j |c_j(t+k) - c_j(t)| <= k): RED, expected failure for k = 2 and 3 (3 links in 2 ticks,
     4 in 3); GREEN from k >= 4 for all 240.
4. Every body the modem is sent (dictionary.body_roots: the four leptons on all 10 slots; proton, neutron and their
   antis on every slot and every one of the 1740 quark triples) moves at most one link a tick: GREEN, also on the
   ticks a member quark stands on +-theta (the proton's sum there is -1, the neutron's 0).
5. Every hadron the dictionary NAMES (HADRONS, roots by _hadron_roots: one left root a quark, one colour each) moves
   one link a tick: RED, expected failure: |sum g| reaches 3 (proton, neutron), 4 (Delta++, Omega-), 2 (Lambda,
   Sigma+, Xi0, K+). A gap this run found: these are unit bits adding up, not the size two.

## Predictions

Predicted before the probes: 1 and 2 red on exactly the 60 (held); the size-two tick flanked by opposite bits
(held: <w theta, theta> = <w^-1 theta, theta> = -1); bodies sent keep one link (held); the coordinator predicted (i)
green: held on the line, FAILED on the links.

## Probes

(a) Change of frame. The stack's level n jumps by 2 on the size-two tick (s_0: theta + n delta -> -theta + (n+2) delta).
    Written against s_0's own root alpha_0 = delta - theta the same move is -alpha_0 + (n+1) delta -> alpha_0 + (n+1) delta:
    a flip with no change of level. The level read from s_0's mirror, l = n + <alpha, theta>/2 (s_0 leaves it fixed),
    moves by -(g_t + g_(t+1))/2 a tick: values 0 (3780), +-1/2 (1680 each), +-1 (30 each): never more than one, but
    in halves; the size-two tick is shared out as two half steps. No split "one link + one to the stack": in the
    modem's form (e12_tick.G_MODEM) each link IS an E9 stack's delta, so the link step and the level jump are one number.
    Does not make target 1 or 2 green in whole links.
(b) The closing root gamma = (1,2,2,3,2,2,1,1) (w gamma = -gamma, <gamma, theta> = 1). On the size-two tick the pair
    (<., theta>, <., gamma>) is (2, 1) or (-2, -1); the gamma bit has its own size two on +-gamma (the W) every tick.
    Structural: no nonzero vector v of E8's lattice reads all roots ternary. By hand: a dominant v = sum m_i omega_i
    != 0 has <v, theta> = sum m_i a_i >= 2 (least mark 2; E8 has no minuscule weight). Computed: on norm 2, max 2
    and exactly 2 roots of size two (v itself and -v); on norm 4 at least 28. theta is a best read-out.
(c) The 60 are Q and Qbar only (the coordinator's count agrees). In bodies: see target 4 (green) and 5 (red: labels).
(d) alpha + omega = 1 holds with omega the share of ticks carrying a bit (E + Q = 30, all 240). Counting the size-two
    tick as two bits: E + sum |g| = 31 for the 60 (alpha + omega = 31/30). Clipping it to one: the day sum
    f = <alpha, b> (Lean, CRY-056) breaks on exactly the 60 (f = 0 instead of +-1), and the mean square of the bit
    moves from 1/2 to 19/40 (= the plain share, CRY-1208). So the 2 is what makes f linear; it is not removable.
(e) The owner's "follow the bits" is the package's rule. Stencil around the size-two tick: (0, +1, -2, +1, 0) on Q,
    (0, -1, +2, -1, 0) on Qbar: the discrete second difference. On one line: back 1, forward 2, back 1, net 0 (a kick
    that changes no net place). On E12's links the three ticks lie on three different links, so the jiggle is
    u = -s n_a + 2s n_b - s n_c: sum u = 0 (no own time), <u, u> = 6 (space-like), 4 links in 3 ticks.
    Zitterbewegung (H-032, CRY-894): the package's is the walk's amplitude beat at 2m a tick; the quark doublet's
    jiggle is a deterministic once-a-day move of the place. Same shape (a trembling with no net drift), no common
    formula found; a lead, not an identity.

## Results

- Proven by hand: |g| = 2 iff w^t alpha = +-theta; no ternary read-out of E8 exists (no minuscule weight).
- Computed exactly (tests): everything above.
- Open: whether "one link a step" means a step on the line (green), on the links over k >= 4 (green), or per tick (red
  on Q, Qbar only). Whether a lone Q is ever on the screen: the modem is sent no naked quark, and every sent body is
  green; the dictionary's hadron labels are not.

## Is it "seriously wrong"?

Not as stated. The 2 is forced by E8 (any read-out has one; theta's has the fewest), it sits only on the quark doublets,
once a day, as the middle of a +1, -2, +1 second difference, and it disappears in every body the modem is sent. It is a
real break of the per-tick rule for a lone quark doublet, and on the four links the jiggle is space-like over 2 and 3
ticks: if a lone Q could stand on the screen, that would be faster than one link a tick. The package does not send one.

## Slips

- First probe of the hadron labels (dictionary.HADRONS) showed sums of 3 and 4: not the size two; recorded as its own
  target (5). The coordinator's expectation that the window form is green on the links did not hold (only on the line).
- The record id CRY-NEW-555 was taken without a number from the coordinator; renumber at the train if it collides.

## Limits

Standard order of the nine reflections only; default link order ('forward then mirror') for the links; lone chronons
and the dictionary's bodies only; the full T_j (with s = sum of other links) not probed.
