# Run 2807: the sets sharing two links as families; Koide's cone on three links

**Searched first.** `registry.py find pairings generations axes links Koide`: CRY-1620 (the three pairings: space's
3 + 1 and the generations' are one split; four generations as corners), CRY-1692 (Lean: the pairings), CRY-1729 (six
places a three could sit; bodies on 2, 3, 4 links tried), ONE-407 (Koide's wheel from the family triangle), ONE-535
(Koide on links is speed^2 = 1/2; no landing found), CRY-1468 (the turn of four, day sums F .. F + 3).

**Tested, and why.** Whether the three groups of sets sharing two links carry three masses under the landing rule
that gives 1/3 for the sets sharing three.

**Predicted before running.** The three groups are exchanged by permutations of our links, so they weigh the same;
a difference needs something that tells the links apart. Held. Koide's cone has no whole point: held, with a proof.

**Results.**
- 36 = 3 x 12, a group a pairing; every landing reading has one value on all 36.
- Koide on three links: Q = 2/3 is speed^2 = 1/2, the cone 3 sum a^2 = 2 (sum a)^2. The left side less the right is
  1, 2 or 3 modulo 4 unless all three are even: descent, no fractions on the cone. None found up to 40.
- Measured leptons (data.pdg): on the cone to 1e-4 in speed^2.
- Target (lepton mass ratios from the pairings): expected failure.

**What it means.** The links alone cannot tell families apart, and Koide's value cannot be a count on links. What
tells generations apart sits on E8's side (day sums under the turn of four). The missing piece is the map that
places E8's content on the links.

**Slips.** The test first asked the data module for 'e', 'mu', 'tau'; its ids are S003, S004, S035.

**Limits.** No map from generations to links was tried here; CRY-1729 tried bodies on links against the masses.
