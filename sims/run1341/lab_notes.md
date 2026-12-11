# run 1341: the rounds of a place as turns by an eighth

## Searched first
registry.py find (rounds turns octonion; eighth turn hop NOT) and seen.py: BOT-339, BOT-369 (TopDown/Rule/ThirdsQuaternion), the cubic-is-rotor-sign box (walk hops cos - sin*u, NOT tied: that the place's thirds carry those turns), TickAsRounds, PowerOfTwoReach (a word for the rule has an odd count of events+NOTs together; full rounds give odd NOTs), batch-read-j piece 3. Nothing found that already ties the rounds of a place to left multiplication by (1+e)/sqrt2.

## Tested
Round a (sum and difference on the pairs that differ in bit a), with a NOT-diagonal D before and D' after on the eight wires. Is D' R_a D = I + L_a, with L_a a signed permutation v -> v xor a, L_a^2 = -1 (an imaginary unit's left multiplication)? Enumerate all 2^12 sign patterns of (L_1,L_2,L_3) with L_a^2=-1 and L_aL_b = -L_bL_a (what left multiplication by orthogonal units of an alternative algebra needs), the NOT counts per round, the six orders of S_a=(I+L_a)/sqrt2, the product against scatter8/8, and which patterns are left multiplications by octonion units (Cayley-Dickson on Bool^3) or are consistent with a pair of quaternions.

## Predicted before (written before the first run)
1. A labelling exists, with the cube labelling Bool^3 and octonion-like units; NOT a pair of quaternions with units i,j,k (the three matchings of a pair of quaternions' i,j,k join into two separate K4's, the three rounds of Bool^3 join into one cube).
2. One NOT per pair, 4 a round, 12 a tick (even), the parity per pair forced odd.
3. The three signed rounds do NOT anticommute (their units do: S_aS_b - S_bS_a = L_aL_b); they do not commute; the six orders give six different ticks (not two).
4. The product is not the rule and not the rule times a signed permutation (entries all +-1 against 2 and -6; determinant +1 against -1); the brief's "differs by a signed permutation" will fail.
5. Associativity matters: L_a L_b is not left multiplication by e_a e_b in the octonions for some triples.

## Results (computed, exact integers, run.py -> results.json; one round)
- The anticommuting sign patterns (L_a^2=-1, pairwise anticommuting, on the cube labelling Bool^3): 128 of 4096, ALL of them left multiplications by the octonion units e_1, e_2, e_4 (Cayley-Dickson) up to the signs of the basis. One labelling, up to basis signs.
- NOTs: each pair of wires needs exactly 1 or 3 (odd, forced); minimum 1 a pair, 4 a round, 12 a tick (even) for every one of the 128. NOTs only before the round: impossible for all three rounds (only the pairs with s=-1 can be done that way; no pattern of the 128 has them all). Hence mixed before/after NOTs.
- The three signed rounds: S_aS_b - S_bS_a = 2 L_aL_b; they neither commute nor anticommute (384 non-commuting pair instances, 0 anticommuting). The six orders give six different ticks (6 for every one of the 128).
- Product vs rule: entries of the unscaled tick are all +-1; det of the tick is positive, the rule's det is -1; the tick is not the rule, not the rule times a signed permutation (P^T scatter8 is not a signed permutation for any of the 128). The tick has an even count of NOTs+events, the rule an odd one (PowerOfTwoReach).
- BUT: rule = T N T^T with N = the NOR of three signs (norSign, seven NOTs) and T the tick, for exactly one sign pattern of the 128 for each of the six orders (a different pattern for each order; none works for all six at once). Found in a search over products P N P' of ticks and inverse ticks with N any diagonal of +-1: 96 hits, all of the form (tick, N with seven minus signs, same tick undone).
- Associativity: L_{e_u}L_{e_v} is not L_{e_u e_v} (checked for six pairs); the tick is not left multiplication by any octonion; same for the quaternion triple e_1,e_2,e_3 inside the octonions.
- A pair of quaternions with i,j,k: the three matchings of the eight wires join into 2 components; the three rounds of Bool^3 join into 1 (the cube). So no relabelling of the eight links makes the rounds the quaternion units' pairings.

## Predicted vs found
1 right. 2 right (also: before-only is impossible; parity per pair odd). 3 right (neither commute nor anticommute; six distinct). 4 right for "not the rule", WRONG as worded for "differs by a signed permutation": it does not; the right statement is that the rule is the tick conjugating the NOR. 5 right.

## Slips
None so far; the first search for "rule = P N P2" was an extra test not predicted.

## Limits
One sign pattern per order gives rule = T N T^T; which (if any) a place has is not shown. sqrt2 scaling left out. Nothing in time or on many places.

## What it is and is not
A computed exact classification on one place of eight links, with the concrete matrices proved in TopDown/Rule/RoundsAsTurns.lean. It ties the form of a round to the walk's hop at an eighth turn; it does not show that a place's thirds carry the turns.
Lean: TopDown/Rule/RoundsAsTurns.lean passed with -DautoImplicit=false, no output, exit 0 (no sorry).
