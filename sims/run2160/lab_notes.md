# run2160: a dictionary between the particle picture (P) and the nucleus picture (N) on the same E8 and tick (9 Dec 2026)

One exploratory run to a brief (a subagent's run). `predictions.md` (closed before `run.py` was written), `run.py`
(a few seconds; `PYTHONPATH=. .venv/bin/python sims/run2160/run.py > sims/run2160/out.txt`), `out.txt`, `results.json`,
`err.txt` (exit code 0), `draft_record.json` (a list of two drafts). Nothing outside `sims/run2160/` touched (read only:
src/python/physics/, `sims/run1937/results.json` for the element g of CRY-1567); nothing filed; no git. 31 checks, none failed.

Labels, said for each statement: **A** = the tick's own frame (`physics.labels.tick_frame_label`, CRY-975, CRY-978);
**B raw** = the older labels as they are (`old_label`, CRY-213); **B via g** = the older label of g a, g the Weyl element
of CRY-1567 (it carries A's colour class, T3, Y, Q onto the older ones on 240 of 240, re-checked). Standard order of
the nine reflections only (A's vectors are stored for that order). N's words as runs 2156 to 2159.

## Searched first
`registry.py find` / `seen.py`: 'ring of five', 'joining root', 'closed three', 'neutral root', 'places generations',
'dictionary nucleon lepton', 'proton root lepton doublet', 'nucleon root lepton', 'closed four mass', 'joiners leptoquark'.
On file: CRY-1834 (N's five places are the five chi of CRY-1676 to 1678 = the five e^c of A; the movers are the 20
singlets, CRY-1678); CRY-1567 (g; places 1..4 = generations, X none); CRY-1622, 1626, 1627 (mass triangles by places);
CRY-1867 (+-u2 is the three-filler of the three added places); CRY-1873 (kind = EO). Not on file (0 hits): the nucleon
roots, the changer, the joiners, the six- and three-fillers in P's names; a closed three or four as a mass term or not;
kind as a charge.

## Results. STRUCTURE (exact integers; every line asserted in run.py unless marked)

**1. The places.** N's five places are the same five roots as A's five e^c (no Weyl image): colourless, T3 = 0, Y = 1,
Q = 1, B - L = 1, f = -6. Against P's ring weights c'_a (`CSB5`/5): <h_k, c'_a> = 1/5 - delta_ka, and

    h_a - h_b = -(c'_a - c'_b),     W h_k = h_(k+1):  N's place k is P's ring place k.

B via g: h_0..h_3 = e^c of copies 1, 2, 3, 4; h_4 = no matter ('other'; CRY-1567's fifth place X). B raw: the five are
a positron-type root of copy -1, an up of copy 4, a leptoquark-type root and two 'other': no common name.
Reading B's own turn H (hub left out, CRY-981; 16 elements): each keeps two fives of product +1, in the older names
(e^c copy 4, nu^c copy 4, three room carriers) and opposites; none shares a root with N's places. They are Weyl images
(one orbit of fives, CRY-1872); the conjugator is not g (CRY-1567's note).

**2. The dictionary (A).**

    N's name                        P's name (A)                         Y     T3     Q    f   (S_e, S_o)  count
    place h_k                       e^c at ring place k                  1     0      1   -6   (-3,-3)       5
    mover h_i - h_j                 neutral singlet (nu^c type) i -> j   0     0      0    0   (0,0)        20
    proton root, slot {i,j}         anti-doublet Lbar, Q = +1, pair {i,j} 1/2  1/2    1   -3   (-9,6)       10
    neutron root, slot {i,j}        anti-doublet Lbar, Q = 0, pair {i,j}  1/2 -1/2    0   -3   (6,-9)       10
    electron root (-p)              L, Q = -1 (left electron), pair {i,j} -1/2 -1/2  -1    3   (9,-6)       10
    neutrino root (-n)              L, Q = 0 (neutrino / Higgs-type slot) -1/2  1/2   0    3   (-6,9)       10
    changer c = p - n               W root (the root the tick reverses)   0     1     1    0   (-15,15)      1
    joiner (6, ring of six)         X root (3bar, 2, 5/6)                 5/6  +-1/2 4/3,1/3 -5              6
    added three of an eight         the three colours of ONE weak member of X (T3 = -1/2 or +1/2: the two eights)

N's slot (the two places with product 0) is exactly the pair of ring places of P's five-type root (20 of 20).
On an eight (added T3 = t): **grade = 3 Y + 2 t T3 on all 240 roots**. By kind (the same on both eights but for p <-> n):

    places 8            5 e^c + 3 X
    six-fillers 28      10 Lbar (the other member) + 15 opposites of u^c (3, 1, 2/3; one five-place, one added empty) + 3 X (the other member)
    three-fillers 56    10 Lbar (one member) + 30 d^c (two five, one added) + 15 Q (one five, two added; one weak member) + 1 W
    movers 56           20 singlets (five to five) + 6 gluons (added to added) + 15 Q + 15 Qbar (between five and added)

So counted by Standard Model kind the 240 = 16 places and opposites (10 e^c type, 6 X) + 56 six-fillers and opposites
+ 112 three-fillers and opposites + 56 movers; quarks first appear with an added place in the name.
B via g: proton roots = positron-type doublet members of copies 1..4 (slots {k, X}) + 6 Higgs-type roots (slots among
1..4); neutron roots = antineutrinos of copies 1..4 + 6 Higgs-type; movers = nu^c of copies 1..4 and opposites (8, the
movers to or from X) + 12 'room carriers'; c = W; joiners = 6 leptoquark (3,2). B raw: every N set scatters over
many kinds (out.txt): no dictionary without g.

Where the names disagree: N's 'proton root' is in P a colourless lepton-doublet member of charge +1 (positron side),
never a quark; N's 'neutron root' is the opposite of P's neutral lepton-doublet root (the Higgs/neutrino slot of
CRY-1627); N's 'electron' and 'neutrino' roots ARE P's left electron and neutrino; N's 'place' is P's right-handed
positron-type root e^c; N's 'mover' is P's mover; N's changer is P's W. Charge agrees: proton root Q = 1, neutron 0,
electron -1, neutrino 0, c = +-1. Baryon number does not: B - L = +1 on p and n (lepton side), and colour is nowhere
on the five places.

**3. Closed threes.** The roots N uses on five places are 72 (an E6): 240 closed triples of roots = 120 of chronons:

    30  lepton mass triangles  e^c_k + L(Q=-1, pair S) + L(Q=0, pair S') = 0, S, S', k all five places
        = in N: h_k = p + n with <p, n> = -1, slots disjoint, k the fifth place (place, electron root, neutrino root)
    10  W vertices             (p, -n, -c) of one slot
    10  (place, opposite of another place, mover)        = 'the one closed three two places share'
    60  (doublet member, opposite member on a pair moved by one place, mover): 30 charged, 30 neutral (the neutrino
        join of CRY-1622)
    10  three movers
     0  neither

So P's lepton mass triangle IS a closed three of N (all 30 of them: CRY-1627's 30 ordered pairs), but it is NOT the
one two places share: that one is a mover vertex in all ten pairs. The mass term with the neutral root on the pair
{i, j} needs the fifth place k and the charged root on the complementary pair: three places and two slots, all five,
each once. Each neutrino root is in 3 mass triangles, 6 mover vertices, 1 W vertex.
All of E8 (A): 2240 closed triples: 360 mass triangles with a neutral doublet root (60 lepton, 180 down, 120 up) of
which N's five places hold exactly the 60 lepton ones; 840 of the same shape with a charged or coloured joining root;
520 gauge vertices; 500 mover vertices; 20 three movers.
B via g on the 60 lepton triples: 24 join e of copy i to e^c of copy j, i != j (never i = i), through a Higgs-type
root; 24 are (e^c of copy j, neutrino of copy i, a CHARGED Higgs-type root): a mass triangle in A, not a mass term in
the older names; 12 (at place X) hold no matter.

**4. Closed fours.** All 30: two Lbar(Q=1) on one perfect matching of the four places other than k and two Lbar(Q=0)
on another matching, sum 2 e^c_k; 3 x 2 = 6 a place; no closed three inside. Not predicted: with n~, n~' the mass
partners of p, p' at k (p + n~ = h_k, p' + n~' = h_k; they sit on the slots of p', p),

    n + n' = n~ + n~' ,      so   p + p' + n + n' = (p + n~) + (p' + n~') = 2 h_k :

a closed four is two lepton mass triangles at one place with the pair of neutral legs exchanged for the other
neutral pair of the same sum (the third matching is the one the four leaves out). Each member is in exactly one mass
triangle at k, and its partner is never in the four. Charges close: 4 x Y(1/2) = 2 x 1, T3 sums to 0.
B via g: 24 fours = (positron-type member of copy i, antineutrino of copy j, two Higgs-type roots) on 2 e^c of a third
copy; 6 (at X) four Higgs-type roots.

**5. The tick (A), all 240 roots.**

    (S_e, S_o) = (-3 Y - 15 T3, -3 Y + 15 T3),   f = S_e + S_o = -6 Y,   S_e - S_o = -30 T3,   sigma = <a, c> = 2 T3,
    the tick flips T3 and keeps Y.

N's kind is weak isospin T3 (for the nucleon roots, Y = 1/2 fixed: the electric charge). B raw: neither kind nor day
sum is a function of the older T3, Y. B via g: charges as A; no matter root keeps its copy under the tick (0 of 128).
Frames a day: place -6, nucleon -3, electron/neutrino +3, mover 0, c 0, joiner -5 = -6 Y each.

## READING (kept apart)
- The dictionary is between NAMES. STRUCTURE is only: the same roots carry both. That a root 'is' a proton or a
  positron is a reading in either picture.
- In A's names the five-place nucleus is the lepton and Higgs sector alone (E6 = 5 e^c, 10 doublets, movers, W, with
  opposites): its 'proton-neutron' pair is a weak doublet, its changer the W, its 'deuteron' p + n = h a Yukawa
  triangle, its 'alpha' two Yukawa triangles re-paired. The quarks are the roots with an added place in their name.
- 'Grade = 3Y +- T3' as the nuclear shell label: a reading of an identity.

## What depends on a choice
The order of the reflections: only the standard order run (A's vectors are fixed for it; label-free parts were done
in two orders by run 2157). The labelling: everything named; A and B via g agree on charges by construction of g,
differ on generation (ring place against copy; B via g is not kept by the tick); B raw gives no dictionary.
T3 in A is the label at the stored phase of the tick: the tick flips it, so 'kind' is a statement at even or odd ticks.
'Mass triangle' = a closed three (ten, five-bar, five-bar) or (ten, ten, five) with a colourless doublet root of
charge 0 in it (CRY-1622's shape); 'gauge' = a gluon, W or X root in it; 'mover vertex' = a singlet in it.

## Predictions: held and FAILED
Held: 1 (same roots; via g e^c of 1..4 and one other; H's five not one kind), 2 (nucleon roots = anti-doublets,
p = Q 1, n = Q 0; c = W; joiners = X, added three = three colours of one member; via g 8 + 12), 3 (30 / 10 / 10 / 60 /
10 / 0; the shared three is a mover vertex), 4 (two matchings), 5 (with the sign -30 T3; I had left the sign open).
Did not know and now known: slot = P's pair itself; three-fillers 10 + 30 d^c + 15 Q + 1 W; six-fillers 10 + 15
opposite-u^c + 3 X (my 'gluons?' for the 3 was WRONG: the gluons are movers within the added three); grade = 3Y +- T3;
a closed four as two mass triangles re-paired (I had predicted only 'not two of them', which is true as sets and
misses the identity). B raw guess 'no matter e^c' loose: one place is a positron-type root of copy -1.
Slips: none that changed a result; a leftover unused comparison (`dd`) in run.py, harmless.

## Limits
Computed, not proven; one order; A's labels and g as given by src/python/physics/ and run 1937. No amounts on roots, no signs of
the bracket (the Frenkel-Kac sign plays no part here), so nothing about the size of a mass. Closed fours of run
2156's kind only (orthogonal, on five places). Not read by a hostile referee. No measurement used.

## New relative to which record
CRY-1834 (places = five chi, movers) and CRY-1873 (kind = EO, changer, e/nu as opposites) had the N side; CRY-1622,
1627 the P side. New: the nucleon roots are the lepton anti-doublets, slot = pair; c = W, sigma = 2 T3, kind = T3,
(S_e, S_o) by (Y, T3) on all 240; joiners = X and the two eights = its two weak members; grade = 3Y +- T3 and the
fillers by kind; the 120 closed threes of the 72 sorted, p + n = h (run 2157) = the charged-lepton mass triangle;
the closed four as two re-paired mass triangles; what g makes of each.

Next computation: the same sorting with the bracket's sign (CRY-1626's cocycle) on a closed four: whether the two
re-pairings n + n' = n~ + n~' come with equal or opposite sign, i.e. whether a closed four is a term or a cancellation.
