# Run 2433: transport on the bond's second face (a root handed across inside a block)

**Searched first.** CRY-NEW-223 (run 2430: the swap at <a, b> = +1, the root a - b across one link, between
neighbours: no binding, the bodies parted in a tick or two); CRY-NEW-224, run 2432 (blocks held by E8's bond, the sum
face: hydrogen held on all ring slots at levels 1 and 2; deuteron not bonded; like charges not repelled; p pbar frozen).
Checked before: p - n is the W root (both Lbar); every proton triple and neutron triple have 1 to 5 quark pairs with
<q, q'> = +1; two positrons have <a, b> = +1 on 60 of 90 slot pairs (0 on 30), two electrons the same; p and e on
the ring slots -1. Opposite charges are on the sum face, like charges on the difference face.

**The rule (modem.places transport=True with blocks='overlap', level K; machine.world.exchange; bus NearFrame).**
After the tick's moves and meetings, any two live places within one level-K block (2^K - 1 steps on every link) are
handed to the machine (a NearFrame); if exactly one pair, a from one and b from the other, has <a, b> = +1, the machine
swaps them, the reflection in a - b (the only reflection of the pair that keeps the total): the root a - b crosses. A
chronon swaps at most once a tick. Bonds (sum face) are found afresh each tick, so a swap may make or break one.

**Predictions (K = 1; the cases of run 2432).**
1. A lone body: undisturbed.
2. Two positrons on a +1 slot pair, one step apart: they swap each tick they stay within the block, so they
   alternate motions: either they bounce apart (one swap, then out of the block) or they move with the mean, held
   (repeated swaps). Not predicted which; repulsion needs the first.
3. p pbar one step apart: swaps move quarks between the two places; where a quark and its antiquark come to stand
   alone at one point they annihilate: some annihilations expected, few whole.
4. Hydrogen on ring slots: still held (p and e have <., .> = -1, no swap between them).
5. Something carried off: no.
6. Deuteron (p beside n, 288 cases): held by repeated swaps in some cases where exactly one quark pair swaps.

**Results (probe.py; exact; transport kept as transport.patch, not in the package).** Overlap, K = 1.
- 1 A lone proton: undisturbed (both).
- 2 Two positrons (90 slot pairs x 4 starts): the same distances with and without transport (<a, b> = 0: 32 held,
  88 near; +1: 120 held, 120 near); with it, 228 of the 240 +1 cases swap, 213 of them three times or more. No repulsion.
- 3 p pbar (288): 3840 swaps, no annihilation, all six chronons left in every case.
- 4 p + e: unchanged (864 of 864 ring cases held; p and e have <., .> = -1, no swap).
- 6 Deuteron (288): 6 cases swap at all (a proton triple and a neutron triple mostly have more than one pair with
  +1, and the rule wants exactly one); held 36, parted 252, as without.
- Running back exact.
What crosses: between two positrons or two electrons always a ring root (neutral; 60 of 60 +1 pairs); between p and n
as wholes the W (charge +1); quark to quark between a proton and a neutron triple a mixture (Lbar 213, L 162+34+10,
ring 133, gluon 125, e 46, e^c 18, W 28).

**Predictions.** 1, 4 held; 2: neither bounce nor hold changed (failed); 3: no annihilation (failed); 6: failed.

**Verdict.** Thrown out: an instant swap between two places relabels what they carry; the distances do not change.
What crosses is named: a neutral ring root between like charges, the W between p and n. Lead: the crossing root must
travel as a chronon of its own (sent, in flight, taken in), not jump: transport and emission are one mechanism.
