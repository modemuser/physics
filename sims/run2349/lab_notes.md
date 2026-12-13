# run2349: a deuteron core, and how the other nucleons fill the slots around it

## Searched first
Run 2348 (CRY-NEW-131): the layers of disjointness 1, 3, 6 among the ten slots (2, 8, 20 with two a slot) are the
roots' own structure; the pair form fills every five, the bracket's hop closes at 2, 12, 20; a centre is missing.
CRY-1898 (a linked deuteron p + n = a place: p and n on disjoint slots), CRY-1904 (a fifth nucleon at the place raises
the lowest Casimir value), run 2347 (deuteron holons; still running). the picture of 13 Dec: a core of crystallised
deuterons, single nucleons on the outside.

## Pieces
1. The core: a linked deuteron p_S + n_T = h_k, S and T disjoint, k the fifth place (read from the roots).
2. The core's own field on a further nucleon root a: <a, p_S + n_T> = <a, h_k> (the pair form against the core).
3. The core's field spread by the bracket's hop of run 2348 (same kind), read as an order by hop distance from the
   core member of that kind (the limit of a field that falls with each hop; no rate put in).
4. Both together.

## Predictions (before computing)
C1. The core's own field takes two values on each kind: lower (cheaper) on the 4 slots that contain the place k,
    higher on the 6 that do not (the core's own slot among them). Two a slot: closures at 8 and 20 of a kind,
    no 2.
C2. By hop distance from the core's slot: 1, 3, 6, so 2, 8, 20 (built in: the slot graph is distance-regular).
C3. The two orders disagree: of the 3 slots disjoint from S two contain k, of the 6 sharing one place with S two
    contain k; so the core's field and the distance from the core pick different slots for the second shell.
    Combined, the closures are not 2, 8, 20.

## Results (out.txt; exact)
30 linked deuterons; every one gives the same picture. Core p on {3,4}, n on {1,2}, place k = 0.
C1 HELD: the core's own field <a, p + n> = <a, h_k> is 0 on the 4 slots through the core's place and +1 on the other
  6 (the core's own slots among them), for protons and neutrons alike. Lowest first, two a slot: closures at 8 and 20
  of a kind. No 2.
C2 HELD (built in): by hop distance from the core's own slot 1, 3, 6: closures 2, 8, 20.
C3 HELD: the two orders disagree (distance 1 holds two slots through k and the core's partner slot; distance 2 holds
  two through k and four not). Field first, then distance: closures 4, 8, 10, 12, 20.

## Reading
A slot through the core's place is cheaper by exactly one count than any other: a linked deuteron core sorts the ten
slots 4 : 6, and with two a slot this is 8 and 20, two of the first three magic numbers, from the framework's own
pair form against the core, with no rate or distance put in. The 2 is not given: the core's own slot is in the dear
class. In the picture of a deuteron core the 2 would be the core itself (the deuteron in its holon), but the field puts the core's own
slot with the outer six: a tension, not resolved here. Past 20 the slots end.
Ported 13 Dec: the logic now lives in physics.matter.slots.hopdist, linked_deuterons, core_field, core_order, closures_two_a_slot (tests in tests/test_slots.py).
