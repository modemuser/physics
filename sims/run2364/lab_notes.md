# run2364: the W layer: a proton and a neutron trade places through the W root

## Searched first
CRY-NEW-147 (run 2363: the table needs a bound triplet, x_t = 1.25 x_c, an unbound singlet, x_s = 0.85 x_c,
g_s/g_t = 0.68; the day pushes on the p-n singlet), CRY-NEW-145 (the W root pairs every proton with the neutron on its
slot; the exchange sign on W doublets uniform), CRY-NEW-146 (spin through the event of two).
New today, exact on all 190 pairs: V.V' = 6 b - 9/2 + (15/2) tau3 tau3', b = 2 same slot, 1 sharing a place, 0 disjoint.

## The rule
A nucleon is a slot k with an isospin state, p_k or n_k = p_k + W (one W root for all). The W layer completes the day's
isospin term: tau3 tau3' -> tau . tau', i.e. the pair |p_k n_l> and |n_k p_l> are joined with the element
(15/2) x 2 = 15 times the bracket's sign eps(W, p_k) eps(-W, n_l) (E_W on one holon, E_-W on the other). With spin
through the event of two the pair energy is 2 w (V.V')_op SWAP_sigma.
No new number: 15/2 is the day's own isospin coefficient; the sign is the bracket's.

## Predictions
W1. The bracket's sign is one sign for all slot pairs.
W2. With it, a p-n pair in isospin one has V.V' = 6 b + 3, the same as two like nucleons: the p-n singlet now pulls
    (+6 w, +18 w) instead of pushing, and the deuteron (spin 1, isospin 0) pulls 54 - 12 b w: 54 w on disjoint slots.
W3. In Wigner's limit with the slots the light nuclei can take, g_s/g_t lands below the needed 0.68 (the triplet grows
    to 54 w while the best singlet stays 18 w to 30 w): t/d and He-4/d come out with one scale fitted; t/d within
    30 per cent of 3.81 when He-4/d is set to 12.72.

## Results (out.txt, out_nuclei.txt; exact; seconds)
W1 FAILED as worded: the raw signs eps(W, p_k) eps(-W, n_l) are mixed (b = 1: 24 minus, 36 plus; b = 0: 18, 12).
The phase-free sign, the W seesaw's own loop eps(W, p_k) eps(-W, n_k), is -1 on all 10 slots. For a Hermitian exchange
A x A^dag + h.c. (A = ad E_W; isospin a unitary SU(2) on the states) the element is eps(W, p_k) eps(W, p_l), which a
rephasing of the neutrons makes +1 for all pairs: the standard tau . tau' (by hand; the loop's -1 is the table's
convention for E_-W against A^dag).
W2 HELD. Two nucleons, pull in units of w by channel (s-wave channels):
    b = 0 (disjoint):        S=1 T=0 +54,  S=0 T=1 +6
    b = 1 (sharing a place): S=1 T=0 +42,  S=0 T=1 +18
    b = 2 (same slot):       S=1 T=0 +30,  S=0 T=1 +30   (Wigner's SU(4) exactly)
  The p-n singlet now pulls exactly as two like nucleons (isospin exact): V.V' = 6 b + 3 in isospin one.
  The mean of the two channels is 30 w for every slot relation: SU(4) in the mean, exactly.
W3 FAILED. Static spin-isospin ground states (all pairs neighbours, distinct slots, every slot choice): t, He-3,
He-4 pull 30.52 w a pair; the deuteron alone picks the disjoint triplet, 54 w. Ratio 0.565 against the 0.84 the
table needs (CRY-NEW-147). From run 2363's curves with one scale: t/d at most 1.59, He-4/d at most 3.46.

## Reading
- With the W layer the day's force has nature's form: isospin exact, the p-n singlet pulling, Wigner's SU(4) in the
  mean (30 w whatever the slots), exactly SU(4) on one slot.
- The one thing off is the deuteron: alone it takes the triplet on disjoint slots, 54 w = 1.8 times the mean, where
  the table wants about 1.2 times (36 w, between b = 1's 42 and b = 2's 30). That disjoint pair is the linked pair
  whose sum is a place (p + n = h): the same over-strong fold seen from the start (24 against 2 inside one holon).

Ported 13 Dec: channels and the static ground states live in physics.matter.seesaws (channels, ground_pull, loop_sign), the light nuclei in physics.matter.few_body.light_nuclei; tests reproduce this run.
