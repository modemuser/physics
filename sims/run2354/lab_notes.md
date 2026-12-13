# run2354: inside the holon: what a deuteron fold costs on the modem's parts and on the day

## Searched first
CRY-NEW-134 (run 2347: a deuteron holon acts as one nucleon in the swap), CRY-NEW-136 (run 2352: the rule that gives
all eight closures: a root sits one higher when it would close a deuteron on the new place with a filled root),
CRY-NEW-137 (run 2353: the swap between holons does not see the fold), CRY-NEW-129 (run 2345: brightness of the
matter roots on the modem's parts), CRY-NEW-130 (run 2346: the day bits of a root), CRY-1935 (along a tick orbit only
the deuteron step binds), CRY-240 (pair cost 1 + pairing).

## Computed
A fold: two roots a, b with a + b = h a place, held in one holon. Any quadratic seen inside a holon changes on folding
by its cross term: Delta_Q = Q(h) - Q(a) - Q(b) = 2 Q(a, b). Taken: E8's own form; each modem part (steady, carriers
2, 3, 5) as in run 2345; the day, the 30 bits g_t = <W^t a, theta>, as in run 2346. For every fold in the shells by
places (a in shell n with its filled partner b, a + b = +-h_n; both sets of eight) and, as a control, every other
meeting of the same a with a filled b (a + b a root that is not a place).

## Predictions (before computing)
I1. E8's form: every fold -1 (a fold binds), as every meeting.
I2. The day's cross term is positive for every fold (the observer pays for the fold) and differs from the other
    meetings: 35 per cent.
I3. Some single modem part gives every fold a positive cost: 45 per cent.
I4. If I2 holds, level = the day cost of the fold gives all eight closures: 80 per cent given I2.

## Results (out.txt; exact; both sets of eight alike)
Cross terms of every fold (a + b = the new place, b filled):
  mover + old place, 2..5 places:  E8 -1; steady 0, two 0, three 0, five -1;        day -6
  three-filler + six-filler {i,j} (the deuteron of the two kinds), 3..5 places:
                                    E8 -1; steady +3/10, two -1/2, three 0, five -4/5; day -12
  from six places on other values appear (steady -1/5 or +1/5 or +2/15; day -5, -7, -8, -10, -15), all days negative.
Control, the same roots' other meetings (sum a root, not a place), four and five places: day -9, -6, -3, 0; the
deuteron fold's -12 is the most negative of all meetings there; a mover's fold (-6) is the same as its other meetings.
I1 HELD: every fold and every meeting is -1 on E8's form.
I2 FAILED: the day's cross term is negative for every fold: the fold binds in the day, it does not cost; for the
  deuteron of the two kinds it binds more than any other meeting (three to five places).
I3 FAILED: no modem part is positive on every fold; the steady part is positive only on the three-filler folds.
I4 not reached.
Slip, caught: from a few lines I guessed the day's cross term is the modem parts weighted 30/d; checked on all 28,920
pairs it fails on 22,578 (out_identity.txt). Not claimed.

## Reading
Inside the holon the deuteron fold binds, and the deuteron of the two kinds binds most in the day. So the second
sentence ('a deuteron in one holon acts as one nucleon, so the nucleus loses a holon's worth of binding gain') is not
seen inside the holon either, after not being seen between holons (run 2353). The first sentence stays an exact rule
that gives all eight closures, undrived. Three rounds on its 'why' (runs 2352-2354) have not found it: stop here and
step back, per the rule of one round per question.
Ported 13 Dec: the logic now lives in physics.matter.day_split.cross_terms (tests in tests/test_day_split.py).
