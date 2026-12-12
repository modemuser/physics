# Run 2271: the shortest chain of meetings from the electron's left to its right

Explore mode. Searched: CRY-212 (the Higgs-like roots meet matter only between two different copies; the mass pairing
is not a meeting, a root and its partner differ by a vector of square 4, a sum of two roots at right angles in 14
ways), CRY-221 (the Higgs-shaped pair is a lepton pair between two copies), CRY-195, CRY-014 (the mass pairing),
CRY-1575 (tick's frame: left meets right on 18 ticks of 30, their sum a root with the Higgs's charges), CRY-648
(zero-diagonal circulant gives masses (0, m, m)). Nothing on file computes chains. New: the chains and their weights.

## Definitions (put in for this run)
- A meeting: root a meets root c and becomes a + c, when a + c is a root (the bracket of E8 is not zero).
- The electron's mass for generation k needs the left electron e_k to become the conjugate of its right partner:
  e_k + c_1 + ... + c_L = -e^c_k, every partial sum a root. L is the chain's length; the c_i are what it meets.
- Old labels (reading B): e, e^c and the copy from `physics.labels.old_label`. Tick's frame (reading A): left electron =
  kind L with charge -1, right = kind e^c, generation = the turning-five label.
- Weight of one meeting: s = (ticks of the day on which both roots carry a bit) / 30 (8 Dec notes); a chain weighs
  the product. A guide for the statistics, not a derived probability.

## Predictions (before running)
1. Old labels, same copy: no chain of length 1 (CRY-212); the shortest has L = 2, one Higgs-shaped root and one
   chargeless root that carries one copy to another.
2. Old labels, different copies j, k: a chain of length 1 through a Higgs-shaped root.
3. Tick's frame: chains of length 1 exist for left with right (CRY-1575).
4. Weights per meeting are order one (1/5 to 2/3), so the shortest chain inside one E8 weighs 0.05 to 0.5:
   no hierarchy of 1e-22 comes from one E8's chains. If this holds, the hierarchy needs many places (statistics
   of the base layer), not a long chain in one E8.
5. Generations: the first-order mass table in old labels has zeros on its diagonal.

## Results (exact; `physics.chain`, under a second)
Old labels: for every copy k, left e_k to -e^c_k: |d|^2 = 4, no chain of length 1, the shortest has L = 2, twelve
chains: six through (Higgs-shaped root, room carrier between copies) and six through (-d, -d^c) of the same copy.
Best weights: copy 1 8/225 = 0.036, copy 2 7/60 = 0.117, copy 3 7/90 = 0.078, copy 4 7/60. Different copies j != k:
|d|^2 = 2, one chain of length 1 through a Higgs-shaped root, weight 1/10 to 1/2.
Tick's frame: 10 left electrons (a pair of ring places {a, b}) and 5 right ones (one place c): c not in {a, b}: L = 1
through a root of kind L (the Higgs's charges), weight 2/5 for all 30; c in {a, b}: L = 2, weight 1/9 for all 20.
Mass tables (singular values; weights as entries):
  old, copies 1-3, first order: 0.470, 0.263, 0.121 (ratios 1 : 0.56 : 0.26); with the length-2 diagonal 1 : 0.33 : 0.14
  old, copies 1-4: 1 : 0.57 : 0.25 : 0.12; with the diagonal 1 : 0.40 : 0.14 : 0.059
  tick's frame, first order: one 1.697 and four equal 0.693; with the length-2 entries one 2.011 and four 0.500
Measured charged leptons for scale: 1 : 0.0595 : 0.000288; electron over Planck 4.2e-23.

## Verdicts
1. Confirmed: same copy, L = 2; half the chains are a Higgs-shaped root and a carrier between copies. Not predicted:
   the other half run through the down quark and its partner of the same copy (-d, -d^c).
2. Confirmed: different copies, L = 1 through a Higgs-shaped root.
3. Prediction failed as stated: in the tick's frame too, left and right on the same place need L = 2; L = 1 only
   across places (CRY-1575's "sum with the Higgs's charges" holds for 30 of the 50 pairs, those across places).
   Both readings agree: the Higgs joins only different places.
4. Confirmed: weights per meeting are order one and the shortest chains are one or two meetings, so the chains of
   one E8 weigh 0.04 to 0.5. No hierarchy of 1e-22 comes from one E8, nor the 1/207 between e and mu: the tables'
   masses spread over a factor 4 to 17 only.
5. Confirmed in both readings: first-order tables have zeros where left and right share a place.

## Reading
The rarity is not inside one E8. With one E8 at every place, it has to come from how the meetings of many places add
up at the observer (the statistics of the base layer), which is where gravity's weakness was read as well. The chain
through (-d, -d^c) ties the electron's mass to the down quark's in the same copy: the shape of SU(5)'s m_e = m_d at
unification (a reading). Weights are day shares, a guide; masses as singular values of the share table are a guide.
