# run2396: where the machine breaks charge symmetry

## Searched first
CRY-1925 (the stabiliser of the five places acts on the nucleon roots as S_5 x Z_2; the changer's reflection swaps p
and n in a slot), CRY-NEW-114 (through the screen protons arrive as (0,0,0,-1), neutrons as (-1,-1,-1,1); own time
-(A + N)), CRY-NEW-183 (t and He-3 have the same pull; about 0.08 MeV of charge-symmetry breaking missing),
modem.screen.charge_image (the screen's image is linear in Y, T3, colour).
## What is tested (exact)
C1. The reflection in the changer c, r -> r - <r, c> c, maps the ten proton roots onto the ten neutron roots, slot by
    slot, and keeps every inner product among nucleon roots: the pull (built from those relations) is charge symmetric.
C2. Through the screen a nucleon's own time is -3Y + T3: -1 for p, -2 for n; the difference is T3 alone, the same
    quantity the light reads.
## Prediction
Both exact. Then the machine has no charge-symmetry breaking of its own in the pull: p and n differ only by their
charge (the light) and by their masses (the down-up step), and the pull can break the symmetry only by reading the
quark masses.

## Results (out.txt)
C1 HELD (exact): the changer's reflection carries the ten protons onto the ten neutrons, each in its own slot, and
back; pp and nn inner products are the same, {1: 30, 0: 15} (pn {1: 10, 0: 60, -1: 30}).
C2 HELD (exact): through the screen protons arrive as (0,0,0,-1), own time -1; neutrons (-1,-1,-1,1), own time -2;
own time is -3Y + T3, so p and n differ by T3 alone: the charge.
So the machine's pull is charge symmetric exactly, and the screen tells p from n only by their charge. Charge-symmetry
breaking of the pull (about 0.08 MeV in t - He-3 by the standard split) can come only from the quark masses, the
down-up step, read by the pull: that is the open neutron question (CRY-NEW-171) and nothing else. Module:
slots.charge_swap; test test_slots.test_the_machine_is_charge_symmetric.
