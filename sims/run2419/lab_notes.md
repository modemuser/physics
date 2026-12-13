# Run 2419: what the world keeps; baryon number

**Searched first.** CRY-824, CRY-827 (Lean: B - L kept by the sixteen's mass pairing), run 2320
(`test_b_minus_l_is_a_cartan_charge`: B - L linear on the four families leaving out a ring place k0; B alone, L alone
not; X roots carry B - L = +-2/3), tests on the plate's kept counts (`test_ring_counts_are_kept`,
`test_passing_the_bit_keeps_every_additive_count_and_is_reversible`), CRY-NEW-213 (the world on E12's tick).

**Asked in the session.** Explicit conservation tests for the world; is there a baryon number, and is it kept?

**Predictions.** (1) The total root in the tick-0 frame is kept through ticks, annihilations and fusions, and with it
every linear label. (2) The total place, the dead staying where they died, moves as one chronon with the total root.
(3) Charge and colour by name are kept at every meeting. (4) The ledger of chronons balances. (5) Baryon number: a
first guess that it is not linear and so not kept by the structure.

**Results (tests/machine/test_conservation.py, 7 tests, exact).**
1-4 confirmed, in gases of 400 with 'annihilate' and with 'fuse', a year each.
5. B - L (particles.b_minus_l, each k0) is linear on all 240 roots: kept with the total root, by E8, whatever the
   meetings. Baryon number alone is not linear (no solution on the quarks and leptons); colour triality is linear
   mod 3 and 3B = sum of colour (mod 3), so B is kept modulo whole units by the structure.
6. The meetings allowed keep B and L exactly: annihilation removes opposites; 'fuse' only makes W, gluons and ring
   roots, and all 784 pairs it can fuse keep both. A gas with 'fuse' keeps B, L and B - L at every tick.
7. Were any two roots of product -1 allowed to make their sum: 2160 of the 6720 pairs change B (630 by +1, 630 by -1,
   the rest by thirds), and every one changes L by the same amount: Delta B = Delta L, B - L kept, the grand unified
   pattern of proton decay (p -> e+ pi0 keeps B - L).

**Slips.** Lepton number first read by name counted the Higgs-like doublets (L roots off k0) as leptons, and B - L
then came out not linear, against run 2320. Corrected: lepton number = B - (B - L), with B - L from b_minus_l.

**Reading.** In this world B - L is conserved by the structure; B and L separately only by the meeting rule. A meeting
that made X roots or any root would allow Delta B = Delta L = +-1. No measurement says protons decay; this is a debt
in plain sight on the rule 'fuse', not a prediction.

**Limits.** B by name is 0 for X, W, gluons and ring; L via B - L depends on the ring place k0 left out; the
families' meaning off k0 (odd values such as 4/3) is not interpreted.
