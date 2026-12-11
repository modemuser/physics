# Run 1351, predicted before the first run (28 Nov, candidate C: amounts on the 240)

Tested: an amount on each of the 240 roots (240 numbers); the sum of amount times root (the first
moment), a vector of eight; whether mirrors and the place rule commute with it; how the 240 numbers
split under E8's mirrors; where the vector of eight sits among them.

Predicted (by hand, before running):
1. Moving the amounts with the roots and then summing is the same as summing and then moving the
   vector: for each of the eight node mirrors and for the place rule, on any pattern. (A two-line
   argument; the run only checks it on fixed patterns.)
2. The first moment reaches every vector of eight: rank 8. Its kernel has 232 dimensions.
3. Spreading a vector v of eight to 240 numbers by pairing (the amount on root r is the pairing of v
   with r) and summing back gives 60 times v. 60 is twice 30.
4. Pairs of roots come in exactly 5 kinds under the mirrors (pairing 2, 1, 0, -1, -2), so the 240
   numbers split into exactly 5 parts that the mirrors do not mix, each once. Sizes, recalled from the
   textbook and from the graph of 120 lines (56 neighbours, eigenvalues 56, 8, -4), not checked:
   1 + 35 + 84 (patterns alike on a root and its opposite) and 8 + 112 (patterns opposite on them).
   So the vector of eight is among the 240 numbers exactly once.
5. Table of the pairing raised to the power k, as a 240 by 240 matrix, eigenvalues with how often:
   k=1: 60 (8 times), 0 (232). k=2: 120 (1), 24 (35), 0 (204). k=3: 72 (8), 12 (112), 0 (120).
   k=4: 144 (1), 48 (35), 24 (84), 0 (120).
   So: the sum of amounts (1) and the second moment, a symmetric 8 by 8 table (36 = 1 + 35), see the
   1 and the 35; the 112 is first seen by the third moment and the 84 by the fourth; the four moments
   together fix all 240 numbers.
6. The one refuting outcome for C as a forced reading: the vector of eight occurring twice or not at
   all among the 240. I predict once.
