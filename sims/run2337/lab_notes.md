# Run 2337: the spin of a level by induction, and the f block
Run 2333 read each level's S^2 off the modes by building the level's whole space: 16 states a place, so 16^5 for a d
level (52 s) and 16^7 for an f level (out of reach). The rule below makes any level free.
## Searched
registry 'lanthanide f block', 'particle hole half filled', 'highest spin level', 'Hund maximum spin': none.
Before: CRY-NEW-116 (run 2333, the modes, H to Kr), CRY-NEW-119 (run 2336, the built order, misses Cr, Nb, Mo, Pd to
Z = 56).
## The rule, by induction on the number k of electrons in a level of n places (open modes of one spin first, Hund)
    S(k) = (1/2) min(k, 2n - k),     S^2 = S (S + 1).
- Base: k = 0, S = 0.
- Step up to half filling: the k electrons all spin up are the state of largest S_z = k/2; S+ = sum_x up_x^dag down_x
  gives zero on it (no place holds a down electron to turn), so it is the top of a multiplet with S = k/2.
- Past half filling: a level with k electrons is the full level with 2n - k holes; the full level has S = 0 and the holes
  carry the spin of 2n - k electrons, so S(k) = S(2n - k).
Proof by hand here, valid for every n; checked against the modes for n = 1, 3, 5 (all k). For Lean: queued.
## Put in
As before: Hund's first rule as the reading of the exchange sign. Order: the screened field's (run 2336).
## Predicted (from the ground configurations as I remember them, before comparing)
R1. The rule equals the modes' S^2 for n = 1, 3, 5 at every k.
R2. Z = 57..103 against NIST: misses exactly where an atom moves an electron between f and d (or s and d) AND that
    changes 2S + 1: Ce (built 4f2, triplet; measured 1G4, singlet: 3 against 1), Gd (4f8, septet; measured 4f7 5d1,
    9D: 7 against 9), Cm (5f8; measured 5f7 6d1, 9D: 7 against 9). La, Pt, Au, Ac, Th, Pa, U, Np, Lr move an electron
    and keep 2S + 1.
R3. Pb (82): NIST gives its ground level in jj coupling, (1/2, 1/2)0, with no LS multiplicity: not comparable; said so,
    not counted.
R4. Over Z = 1..103 (Pb aside): 95 of 102 right, misses Cr, Nb, Mo, Pd, Ce, Gd, Cm.
## Results (valence.hund_spin_squared; test_valence.test_the_spin_rule_holds_by_induction_and_reads_the_whole_table)
- R1 HELD: the rule equals the modes' S^2 for n = 1, 3, 5 at every k.
- R2 HELD exactly: in Z = 57..103 the misses are Ce (3 against 1), Gd (7 against 9), Cm (7 against 9), and no others.
- R3 HELD: Pb not comparable (jj coupling), set aside.
- R4 HELD exactly: 95 of 102 right; misses Cr, Nb, Mo, Pd, Ce, Gd, Cm.
## What this says
The spins of the whole table to Lr follow from one step proven for every level size: the base (an empty level) and the
rule for adding an electron. Where the table fails it is never the spin rule; it is which level the next electron
enters. All seven misses are atoms that move an electron between nearly level s, d and f places (Ce's singlet is the
one where even Hund's rule across two open levels fails: 4f1 5d1 coupled to S = 0). That choice needs each atom's
energies with exchange: the engine for the next runs, built on He and Li first.
## For Lean
Queued as item 14 in notes/lean-queue-cloud.md (the induction on n places, on item 13's modes).
