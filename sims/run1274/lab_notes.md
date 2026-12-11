# Run 1274: the next tests of the four leads on the eight-slot box (BOT-228 to BOT-231)

Probe, one round. Code: `common.py`, `t1.py` to `t13.py`, `e8scan.py` (in order of the sections; they import the exact engine of `sims/run1269/run.py` unchanged: `Wave`, `make_box`, `render`; floats are used only where a line says so). Results: `results.json`. No Lean.

## Searched first

- `registry.py find chord box quarter`: BOT-226, BOT-227, BOT-131, BOT-154 and others: the box is BOT-226/227; the four leads are
  BOT-228 to BOT-231. `seen.py Cartan matrix`: BOT-231 and Physics/E8/Storeys.lean (Cartan matrix, Bourbaki order; node 4 is the branch).
- Read: the four records' `open` notes, notes/hub-and-box-second-read.json (verdict C), run 1269's lab notes and engine,
  `Physics/E8/Storeys.lean` (E8 = Mathlib's Cartan matrix, highest root 2,3,4,6,5,4,3,2), `TopDown/Matter/ComplementCharge.lean` (weights w5 put in).

## Tested

1. BOT-228. The box's own binary tableau: pull the chord flip through the Clifford part of the box (quarter turn, link signs, Hadamards; the eighth-turn latch
   left out) to get two linear maps x, z from the 256 chords to 8 bits (X part, Z part of the Pauli the chord becomes at the end).
   Then: does the box give a quadratic form on chords (q = x.z, the Y-count), a bilinear form (the commutation of two pulled-back chords),
   with 120 ones (E8 roots mod 2) on the 256 chords, and what do these do to the 112 + 128 and to the 16 kernel chords?
   Second: the box's own overlap |<psi_c|psi_c'>|^2 of the final states of the exact box (latch in) on the 240 other chords, tested against E8's
   root inner products (a block table of counts: 112 type with whole coordinates, 128 with halves). A map of the 240 chords to the 240 roots that
   carries the box's grouping and respects something more than the count needs the two count tables to agree: it is tested that way (necessary, not sufficient).
2. BOT-229. Does the box group the 112 (even chords outside the kernel) as 28 blocks of 4? The blocks that the box's linear maps force (cosets of the
   kernel of z on the 16 kernel chords), the box's symmetries (the ring's dihedral group, with and without the latch slot), and whether blocks line up with the 28 pairs of slots.
3. BOT-230. Functions on the 16 keys that the box makes with no weight put in (output Pauli weight, overlap of renders, the symmetry orbits on keys, the latch key);
   how many of the 120 coordinate and 20160 linear matches of the keys with the 16 even choices among five carry the box's function onto the map's own weight-free function (the size of the choice: 0, 2, 4).
4. BOT-231. E8's diagram (Bourbaki: 1-3, 3-4, 2-4, 4-5, 5-6, 6-7, 7-8) as the links, with a quarter turn on each link instead of a sign:
   phase i^(-1) per link and per pair of slots on (that is i^q(x) with q = x.M.x/2 the Cartan form mod 4, V1), also i^(+1) (V2); node phase a quarter turn each tick.
   Also the sign version, the ring of eight with the same quarter-turn links (fair comparison), the affine ninth node (9 slots).
   Latch (eighth turn) at the branch node (node 4) and for comparison at each other node. Round of t ticks for t = 1 to 17: first layer, chord flip,
   then t - 1 layers (t = 1: flip then one layer), then the latch; my reading of "a round of t ticks", the baseline is t = 2. Scanned in floats only (all chords together; the baseline is
   checked to reproduce run 1269: 16 renders, 4 outputs, refocus at round 3, round 6 on 3 or 4). Hits were NOT rechecked exactly (the exact engine is ring-only); tick 17 for E8 with sign links is the GF(2) fact of the second reader.

## Predicted before (saved before the first real run)

1. The box's Pauli tableau of the Clifford part: x has rank 4 with kernel exactly the 16 chords of slot k = slot k+4 (the render). The form q = x.z is NOT the E8 form:
   its count of ones on the 256 chords will not be 120 (or, if it is, it does not carry the 112 + 128 onto the roots). Least sure: that q is degenerate (it comes from a rank-4 x).
2. The box's overlap table on the 240 will not match E8's block table (112 + 128, inner products 2, 1, 0, -1, -2 with 1, 56, 126, 56, 1 each). So no map built from the box's data respects inner products. Not a proof that none exists.
3. BOT-229: the kernel-of-z on the 16 gives blocks of some size (guess 4, so the 112 splits into 28 blocks of 4 as a count), but the blocks do not correspond to the 28 pairs of slots (the ring's dihedral group is far from S8; its orbits on the 112 are of size up to 16 so cannot be 28 or 4 cleanly).
4. BOT-230: the box without weights singles out the latch key (key 2) and the ring's reflection pairs two others, orbits on keys 1 + 1 + 2 at best; so it does not pick a three-colour 3 + 1 + 1 pattern; the 120/20160 matches are only cut by a small factor.
5. BOT-231: with a quarter turn on each E8 link the box does not refocus (3 or 4 outputs for all chords) at any round length 1 to 17 with up to ~12 rounds, at the branch-node latch. Least sure.
Report: no mechanism found in this test, with what was tried and not tried. Nothing is closed.

## Results

Scripts: t1 (states of all 256 chords, exact engine, latch on and off), t2 (tableau), t3/t4 (phases), t5 (overlaps, E8 table), t6 (symmetry groups),
t7/t8 (invariant quadratic forms), t9/t10 (blocks of 4), t11 (keys), t13 (matches, one-way box), t12 + e8scan (BOT-231, floats, 12 minutes). Numbers are computed unless a line says by hand.

### BOT-228 (the 240 and E8's 112 + 128)
- Tableau (computed; verified against the exact engine for all 256 chords, latch off): pulling the chord flips of the three rounds through the Clifford part gives, for chord c, a Pauli with
  X part x(c) and Z part z(c), both linear in c. x has rank 4, kernel exactly the 16 chords slot k = slot k+4. **z = 0 for every chord**: the Z parts cancel over three rounds.
  So the box's own quadratic form x.z is zero on all 256 chords, and the commutation form of two pulled-back chords is zero. (Second reader: with the latch left out the three rounds refocus exactly, every chord ends on one basis state, and a Z part only changes a global sign there; so z = 0 was to be expected and the tableau test could not have shown more. All the structure that is left, the 32 groups and the phase bit, comes from the latch, which this tableau leaves out.) The tableau carries the key bits and nothing else.
- With the latch in (exact engine, floats of the exact numbers): the chords come in 32 groups of 8 with the same state up to a global phase (not 16 groups of 16). Within a render class the 16 states are of two kinds,
  differing by the sign pattern (+,-,-,+) on the four outputs; the kind is the F2-linear function d1+d2+d3 of the key-difference bits of the chord (ANF over chord bits and d: exactly these three terms, independent of the chord). So the box's phase data is ONE bit on the kernel; the 8 chords with that bit 0 are W3.
  The 112 are 14 groups of 8.
- Parity is exactly orthogonality: every even chord's state has overlap 0 with every odd chord's state (|overlap|^2 over all 256x256 takes only 0, 1/2, 1). In E8 a whole-coordinate root is orthogonal to only 64 of the 128 half-coordinate roots (inner product 1 for 32, -1 for 32), so the box's grouping does not carry E8's inner products (necessary test failed; a map equal on the count only).
  Each chord has 8 chords at overlap 1 (same state), 8 at 1/2, 96 at 0 among the even 112 (the same for every chord); E8 gives 1 (the opposite root) at inner product magnitude 2, 48 at 1, 62 at 0 within the whole-coordinate roots. No match of the profile.
- Quadratic forms (computed, exhaustive over the forms invariant under the box's symmetries): under the ring's dihedral group (16): 32 invariant forms, 8 with exactly 120 ones, all nondegenerate, none zero on the 16 kernel chords. Under all slot permutations that keep the 16 renders (384): 8 forms, 4 with 120 ones, none zero on K.
  Under those keeping the 32 states (96): 64 forms, 8 with 120 ones, none zero on K. Under only the ring reflection that fixes the latch slot (2): 2^21 forms, 229376 with 120 ones, none zero on K. None is constant on the 16 renders or the 32 state groups. (Second reader: the 'none zero on K' test could not pass for any form with 120 ones. 120 ones on eight bits forces a nondegenerate form of minus type, whose largest totally singular subspace has dimension 3, and K has dimension 4. So this part is a theorem about the form, not a finding about the box.)
  By hand: a quadratic form constant on the 32 groups has the 3-dimensional W3 in its radical, so it is degenerate; E8's form mod 2 is not. So no form of E8's kind is a function of the box's final state; one that has 120 ones can only be put on the chords themselves, from outside the box's data.
- Tried: the box's tableau (x, z), its Y-count form, the commutation form, phases on outputs, state overlaps, quadratic forms invariant under four groups of slot permutations, and the 120-ones and zero-on-K test. No mechanism found in this test.
- Not tried: the box with different chords pressed in different rounds (a 3 x 8 bit input, which could give a larger form); the latch angle as a Pauli-sum (conjugating the chord through the eighth-turn exactly, not dropping it); a map of the 240 chords onto the 240 roots equivariant for a subgroup of W(E8) (the box's group has orders 16, 96, 384); the pairing of opposite slots as the antipode of a root (a fixed-point-free involution on the 240 that the box respects).

### BOT-229 (112 = 2n(n-1) at eight; 28 pairs times 4)
- The box's finest grouping of the 112 is 14 state groups of 8 (not 4). A grouping in 28 blocks of 4 needs a 2-dimensional V inside W3 (7 candidates). The box's symmetries that keep the 32 states (96 slot permutations) keep exactly one such V
  = {0, 01100110, 10101010, 11001100}; the ring reflection fixing the latch keeps 3 of the 7; the 384 group (renders only) keeps none. With that V the 112 splits into 28 blocks of 4 (computed). It is one chosen subspace of a pick of seven (second reader: any 2-dimensional V inside W3 gives 28 blocks of 4, since 112 / 4 = 28; the 28 is the count 7 even nonzero keys times 4 cosets, not a property of the pick; only the choice of V is the symmetry's); the symmetry that picks it is the box's own slot symmetry but V is not forced by the box's amplitudes.
- It does NOT line up with the 28 pairs of slots: V has no ones on slots 0 and 4, so in every block the four chords agree on slots 0 and 4 (and on exactly those two); the 96 group has orbits 4, 6, 6, 12 on the blocks and 1, 3, 12, 12 on the pairs of slots.
- The box's symmetry orbits on the 112 (computed): ring dihedral 8 x 10 and 16 x 2; ring with the latch 2 x 52 and 1 x 8; 96 group 12 x 6, 16, 24; 384 group 24, 24, 16, 48. No orbit of size 28 or 4, no S8 anywhere.
- An arithmetic remark (not a result): 112 = 96 + 16 where 16 = 24 non-opposite pairs of slots x 4, plus the 4 opposite pairs x 4, and the 4 opposite-pair chords (weight 2) lie in the kernel K. But the 112 chords sit outside K, so that reading would give the 16 of K, not the 112.
- Tried: blocks forced by the tableau (none: z = 0), phase groups (8), the box's symmetric groups and their invariant 2-dim V, equivariance of the blocks against slot pairs. No mechanism found in this test.
- Not tried: a different rule for pressing chords (pairs of rounds); the Pauli action of the eighth-turn; a bigger symmetry (the box's gate-level symmetry in the hub's nine-box structure); the full unitary symmetry of the layer (not only slot permutations).

### BOT-230 (the sixteen renders and the sixteen kinds)
- Without weights the box does single out one direction among the keys: the renders of keys a and a+4 (the bit of key 2: slots 2 and 6, the latch slot put in) share an output with probability weight 1/2 (8 pairs of keys); every other pair shares none. This is the only box-made structure on the 16 keys found (the overlaps of states are 0 for different keys).
- Symmetry orbits on the 16 keys: ring (16): 1, 1, 2, 4, 4, 4; ring with the latch fixed: 8 fixed keys and four pairs; single-key vectors split 1 + 2 + 1 (keys 0; 1 and 3; 2). The three colour keys are not permuted by the box: no 3 + 1.
- Matches: 120 coordinate (5 dropped chi x 4! orders); 24 of them put the latch key on the weak chi (by counting; this uses nothing but the latch key). With the weights put in on the keys (three colour keys -1, the weak key 3 in thirds), 6 keep charge for each choice of weak key, 24 in all; with the latch key as the weak key 6 (the three colour orders, which charge cannot tell apart). So the latch key can stand in for the choice of the weak key (second reader: the cut 120 to 24 is 120 / 5, which any identification of one key with one named chi gives; it uses the latch slot, itself put in, and the weak chi, itself put in; the box also marks the key at a quarter turn from the latch, by the phase bit, so the keys split 1 + 1 + 2, which does not give a 3 + 1 pattern); the weights (-1/3, 1) are still put in on both sides, and the 3! orders are not pinned by anything. Linear: 20160 matches; the latch direction fixes a nonzero kind direction in 1344.
- The one-way box (my reading of notes/tower-box-wiring: 8 particle slots front f_k and back b_k, one W slot, the W+ move f_k=1,b_k=0,W=0 <-> f_k=0,b_k=1,W=1 on each key; phases move nothing): conserved linear counts have dimension 5 (computed): f_k + b_k for each of the four keys, and W + the sum of the f_k. Any weights on the four f_k are kept (w_b_k = w_f_k - w_W): charge is kept for a five-parameter family; the weak step is w_f - w_b = w_W for every key, so the one-way box makes the weak step equal for the four keys but does not pick the values. It was not built as a unitary (the tower's code is not in hand, the wiring is a reading), only its moves counted.
- Tried: output weights, overlaps, symmetry orbits, the latch key, counts of matches, the one-way count of moves. No mechanism found in this test that picks the weights; the latch slot does pick one key.
- Not tried: the one-way box as a full wave with the HS step, the tetrahedral face links and the three-beat day; where its latch on corners 4, 5, 7 breaks the symmetry of the colour keys; the Higgs bit.

### BOT-231 (E8's diagram with a quarter turn on each link)
- Floats, 8 slots (and 9 for the affine node), all chords together; link phase i^(-1) and i^(+1) (V1, V2), the sign for comparison; quarter turn on each slot; round of t = 1 to 17 ticks, up to 60 ticks in all; latch on every node in turn (node 4, index 3, the branch, included). 1275 settings in all (3 graphs x 3 link phases x 17 lengths x every node as latch).
- Quarter-turn links never refocus within the scan (at most 12 rounds and 60 ticks; a quarter-turn link is a controlled-S, which is not a Clifford gate, so no finite binary period is to be expected, and the sign layer's refocus is a Clifford fact; the second reader reproduced the ring and E8 numbers by his own code): the smallest number of outputs a chord is spread over at any round: E8 diagram 256, ring of eight 128, E8 with the affine node 512 (all 272 + 272 + 306 settings with a quarter turn, both senses). So the Cartan matrix mod 4 as links gives no refocus in this layer. The ring of eight with quarter-turn links does not either, so it is the link phase, not E8, that kills it.
- Sign links (check): E8 diagram refocuses at t = 17 in one round (one render, all latch nodes), as before; but the scan stopped at 12 rounds, and the E8 sign layer has a tick period of 34 (refocus tick 17, then every multiple of 17), so lengths 1 and 2 (17 rounds) were never reached. Second reader, exact: at t = 2 (the box's own round length) E8 with sign links and the latch refocuses at round 17 (34 ticks) to 16 outputs for every chord (16 renders, one fixed 16-output support), not to the box's four; the scan's 'refocuses only at t = 17' is a limit of the 12-round cap, not a fact. The ring of eight at t = 2 and the baseline reproduces (round 3: 4 outputs, 16 renders; round 6: 3 or 4). **New, but not special to E8 (second reader)**: the E8 diagram with the affine node (nine slots) with sign links does refocus at many round lengths (it is the total tick count that matters, not the round length: the 9-slot layer's binary refocus tick is 60 and every hit has t times rounds equal to 30 or 60; the ring of eight with sign links refocuses at most of the same lengths, 112 of 136 settings; exact recheck of five hits by the second reader holds) (t = 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16 give at most 16 outputs at some round), for 55 of 153 latch/length settings; best 1 to 4 outputs at t = 3, 5, 6, 10, 12, 15; at t = 2 only 14 outputs at round 5 (latch node 4). None gives the box's 16 renders of 4 outputs at round 3 with t = 2.
- Tried: quarter-turn links (both senses) at 17 round lengths, every latch node, the branch node, three graphs. No mechanism found in this test through E8's diagram for the three-round refocus.
- Not tried: other readings of Cartan mod 4 (the diagonal 2 as a half turn; a controlled-S gate as a different gate, not diagonal phases); a latch of a different angle; chord flips at different positions; exact (not float) rechecks; the affine node with a different attachment.

## Slips and failed predictions
- Prediction 3 failed in part: the kernel of z is nothing (z = 0); the blocks of 4 do not come from the tableau, but from the box's symmetry (the unique invariant V) over the 8-blocks of the phase bit.
- Prediction 2's table: I predicted a mismatch of the whole table; it held, with the sharper fact that parity is exact orthogonality in the box and not in E8.
- First reading of the E8 diagram's branch node as index 3 (Bourbaki node 4): checked against the Lean file's highest root (2,3,4,6,5,4,3,2).
- t7 printed a 20000-form truncation for the 2-element group; t8 redid it over all forms.

## Limits
- BOT-231 scan: floats, a limit of 60 ticks, supports counted at 1e-9, the reading of "a round of t ticks" is mine (t = 2 is the baseline). Not exact.
- BOT-230 one-way box: counted moves only, from the notes' words.
- The box's symmetry groups are groups of slot permutations; the unitary symmetries of the layer are not enumerated.

## What it is and is not
A probe of four leads, one round. It found structure (the phase bit W3, the 28 blocks from a symmetry-picked V, the latch key as the one distinguished key, the affine node refocusing) and found no mechanism that carries E8 into the box. Nothing is closed; no coincidence is claimed.
