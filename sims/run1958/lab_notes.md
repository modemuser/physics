# Run 1958: which combinations of roots occupy all four links (5 Dec 2026 session; follows run 1957 of 8 Dec in the records' dating)

Machine side for the day sums; E12's four null links as a lattice. Exact integers; uses `src/python/physics/`. Not committed, registry not touched.

## Searched first
- `registry.py find` (links occupied combination colourless; hadron baryon meson frame four links) and `seen.py` (flat quark triple links; colour singlet frame sum zero entry): nothing on combinations sorted by links occupied.
- Read: CRY-1621 (run 1957: 146/80/12/2), CRY-1561 (colourless = no ripple of three, tick's-frame labels), CRY-1559, CRY-1620, CRY-1619, CRY-1622, CRY-155, and found on the way CRY-1520 (run 1929: frames added; time-like or space-like is by own time T, not by colour) and CRY-1051 (f mod 3 is the tick's-frame triality).
- NEW relative to CRY-1621: which link is empty and what it is tied to; combinations; the order of the tick. NEW relative to CRY-1561: colourless (either dictionary) set against links occupied. NEW relative to CRY-1520: that record asked time-like or space-like of summed frames; this one asks for zero entries. REPRODUCED: CRY-1621's counts; CRY-1561's 72 roots without a ripple of three; CRY-1051's congruence.

## Tested
Single quarks have no height in 3 + 1 and are not seen; "only certain combinations actually live in 3+1D".

Definition (run 1957): frame(α) = (f(C4^i α))_(i=0..3) = (⟨α, b_i⟩), b_i = C4^(-i) b, b the day vector, C4 = s_0 s_8 s_7. A link is occupied where the entry is not 0.
Two extensions to a set S, both done:
- SUM: frame(S) = Σ frames = frame of Σ α (the map is linear); a link is occupied where the sum is not 0.
- UNION: a link is occupied if any member occupies it.
Colourless, two dictionaries: old labels (total (p_1, p_3) = 0; the default) and the tick's frame (no ripple of three in the summed bits, CRY-1561).

## Predicted (before the run)
- P1. The three colours of one quark kind fill four links; every colourless quark triple does.
- P2. A quark with an antiquark of the opposite colour fills four.
- P3. No coloured combination of two or three quarks fills four: 'fills four' = 'colourless' on quark combinations.
- P4. A neutrino is on three links; which partners complete it; is the missing link the same for the three generations.

## Results (all exact counts; old labels and standard order unless said)
0. Reproduced: 146 / 80 / 12 / 2. STRUCTURE: link i is empty iff ⟨α, b_i⟩ = 0; each b_i has 28 roots perpendicular to it (4 × 28 = 112 = 80 + 2·12 + 4·2). In the tick's frame Y = −f/6, so the roots with link 0 empty are exactly the 28 of hypercharge zero there: 6 gluons, 2 W, 20 singlets. A flat root is a root that some power of the turn of four carries to one of those.
1. The 80 flat roots are listed in out.txt with both labels, frame, missing link, day sum, own time.
2. Missing link. The generations' frames are cyclic shifts, so all four generations of a (kind, colour) are flat together and the missing link steps by one per generation: missing link = (generation + s) mod 4 with s fixed by kind and colour: ν: 0; d c1, d^c c3b: −1; d c2, d^c c2b: +1; u c3, u^c c3b: +2; u^c c2b: 0. Each link is the empty one for 16 matter roots and 4 others. So: tied to the generation (three generations of one state miss three different links), offset by kind and colour; not a map colour ↔ link. Flat colours per kind: u 1 of 3, d 2 of 3, u^c 2 of 3, d^c 2 of 3: 56 of the 96 quark roots are flat, 40 are on four links. In the tick's-frame labels: of 150 quark roots 52 are on three links, 6 on two, 92 on four; of the lepton doublets 4 of 20 are flat.
3. Pairs (28680): table by (links of a, links of b, union, sum) in out.txt. SUM fills four for 19778; colourless (old) among them 3238 of 4746; coloured 16540 of 23934. Pairs with a + b a root (6720): SUM is that root's frame; with a + b = 0 (120): empty.
   Quark pairs (4560): SUM fills four: colourless 480 of 768 (62.5%), coloured 2944 of 3792 (77.6%). UNION: 692 of 768 (90.1%), 3504 of 3792 (92.4%).
   Quark triples (142880): SUM fills four: colourless 5504 of 8192 (67.2%), coloured 84944 of 134688 (63.1%). UNION: 8120 of 8192, 133304 of 134688. No triple falls below three links under SUM (|T| is at least 2).
   Closed triples (2240): the sum is zero, SUM occupies nothing; UNION: 2152 fill four, 88 stay on three; all colourless.
   Tick's frame (150 quark roots): pairs without ripple of three: SUM fills four 1008 of 1875; with ripple 5884 of 9300. Triples: 18616 of 31250 without; 376400 of 520050 with.
4. P1 FAILED under SUM: the three colours of one kind in one generation fill four for 8 of 32 (u and −u only; d, d^c, u^c and their opposites have the middle colour's ladder with a zero, and the sum is three times the middle ladder); colourless triples 5504 of 8192. Under UNION it holds for the 32 (trivially: one colour of each kind is on four) and for 8120 of 8192.
   P2 FAILED under SUM: 480 of 768 (48 of the failures are b = −a, sum zero); UNION 692 of 768.
   P3 FAILED both ways: exceptions 'coloured and fills four': 2944 pairs, 84944 triples (SUM); 'colourless and does not fill four': 288 pairs, 2688 triples. Coloured quark pairs fill four more often than colourless ones.
   What decides instead: SUM fills four iff Σα is perpendicular to none of b_0..b_3. For ladders it is a matter of the size of the sum's own time: every quark triple with |T| ≥ 22 fills four (colourless or not); misses occur only for |T| ≤ 18. Colour is two other linear forms (p_1, p_3) and does not enter.
   P4: ν of generation g misses link g mod 4 (1, 2, 3, 0): a different link for each generation. Completing partners under SUM: 157 of 239 for every neutrino. Same generation: e (same sign: fills four; the opposite e, where the sum is a W-type root: fills four); e^c: four; ν^c of the same generation and sign: stays on three; one of the two W roots completes it (the one whose sum is the charged lepton), the other does not; its opposite gives nothing.
6. Hostile check.
   - Order of the tick, all 256 (old labels fixed, frame of the turn of four): the counts are 146/80/12/2 for 128 orders, 150/72/16/2 for 64, 146/88/0/6 for 64. e^c and ν^c are on four in all 256. ν is flat in 192, e is flat in 192, both in 128; 'ν flat and e on four' (CRY-1621's unpredicted finding) holds in 64 of 256 (the standard order among them); in the paper's literal order it is the other way round (e flat, ν on four). Flat quark roots: 48 or 56. In none of the eight orders tried is P3 near true (colourless triples filling four: 5152 to 5792 of 8192; coloured 84944 to 92608 of 134688).
   - Dictionary: both give no coincidence (3b, 3c against 3e). Tick's frame has one exact fact: f ≡ −triality mod 3 (CRY-1051), so a combination with triality not zero always occupies link 0; that is the opposite of the picture on that link, and links 1 to 3 are not protected.
   - The four links: permuting them or reversing the turn changes no count. The latch's four (α, s_1α, s_1s_2α, s_2α) as another four: 176/24/36/4, flat matter only 8 u and 8 d, leptons mixed; P3 fails there too.

## Reading (item 5)
Not supported in the form asked. STRUCTURE: 'flat' is one linear condition, ⟨α, b_i⟩ = 0 for one of four vectors of norm 30; colour is a different pair of linear conditions; the two are independent on quark combinations in both dictionaries. 40 of 96 single quark states are on four links, colourless triples fill four no more often than coloured ones, and which leptons are flat changes with the order of the tick. What the flat ones are instead: the roots that a turn of the generations carries onto a root with no day sum (in the tick's frame: no hypercharge: a gluon, a W or a singlet): flatness is about the day sum's zero in one generation, a hypercharge-type statement. READING that would be needed for the picture: a rule that ties a combination's colour to its products with the b_i; none is in the structure, and in the tick's frame the one exact tie goes the other way on link 0.

## Slips
- First print of the triality check used a test that passed for either sign; corrected: f ≡ −triality mod 3 for 240 of 240 (f ≡ +triality for 78).
- numpy integers printed raw in the first pass; cleaned in `say`.

## Limits
- SUM and UNION are constructions by hand (as CRY-1520 said of adding frames); no rule of the model yet says how frames of several roots combine or align.
- Old labels are fixed while the order of the tick is varied; a labelling carried along with the order would give the standard order's table again (all orders are conjugate, CRY-258). So the order-dependence says: the result depends on how the labels sit against the order.
- Generations 1 to 4 are all used; 'one generation' means equal |generation|.
- No comparison with measurements.

## Draft title for a record
Combinations on the four links: 'fills all four links' does not coincide with 'colourless' (quark triples: 67% of colourless and 63% of coloured fill four under the sum rule; three colours of one kind fill four only for u); the empty link steps with the generation; and which leptons are flat depends on the order of the tick (neutrino flat with electron on four in 64 of 256 orders).
