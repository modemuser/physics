# run2164: predictions, closed before run.py was written or anything computed (9 Dec 2026)

Question: what E8's algebra gives, exactly and with nothing adjusted, for the worth of a pair, a three, a closed four,
and for what joins next. Objects: the tick's five places h_k, the 10 + 10 proton and neutron roots (CRY-1873), the 30
closed fours, the bracket in Frenkel and Kac's signs (run 2161's file). Measured numbers (run 2162's loader) are a GUIDE,
looked at after the counts.

Searched first: `registry.py find` 'root subsystem D4 closed four', 'saturation mutually orthogonal four place',
'Casimir cluster energy', 'fifth nucleon', 'obtuse product -1 three', 'coarse triangle Be-8': 0 hits each.
`seen.py` 'D4 closed four', 'exchange term': 0; 'saturation', 'Casimir', 'fifth', 'three-body': old-map lines only
(pair Casimir of a contact rule on colour; CRY-158 'bond saturation < 6 A' on the net of twelve). On file and built on:
CRY-1872 (closed threes reached 0/1 for d, 0/1/4 for t, 0/1/2/4/10/16 for He-4 over slot choices), CRY-1873, CRY-1884,
CRY-1886, CRY-1888 (signs), CRY-1890 (1 : 3.81 : 12.72 against 1, 4, 10 and 1, 4, 16), CRY-1892 (links between fours),
CRY-1894 (a closed four is one step of 2 E8; the test proposed there). Not on file: the TYPE of the system a cluster
generates, quadratic quantities, the fifth root's products, cross counts between fours, the largest obtuse sets.

## 1. Clusters as root systems
- d with <p,n> = -1: A2 (6 roots, 1 closed three up to sign, rank 2). d of one slot (<p,n> = +1, p - n = c): also A2.
  d with <p,n> = 0: A1 + A1 (4 roots, nothing).
- t / He-3: best class A3 (12 roots, 4 closed threes); others A2 + A1, 3 A1.
- closed four: D4 (24 roots, rank 4, 16 closed threes up to sign), holding +-h as half sums; no non-zero bracket among
  its four members. Non-closed fours: A4 (20 roots, 10 threes) and smaller products (A3 + A1, A2 + A2, A2 + 2A1, 4A1
  without the half sum); perhaps D4 by another route. I do not know the list of classes.
- Table against 1 : 3.81 : 12.72: PREDICTION: no single integer attached to (A2, A3, D4) or to any other triple of
  classes is within 10 per cent on BOTH t/d and He-4/d. Known misses: closed threes 1 : 4 : 16, roots 1 : 2 : 4,
  dimension 8 : 15 : 28, Weyl orders 1 : 4 : 32. If something hits I expect it to be one of many tried (to be counted).

## 2. Quadratic quantities
- |sum of roots|^2: d(-1) 2, d(slot) 6, closed four |2h|^2 = 8. Sum over pairs of products: d(-1) = -1, closed four 0
  (members orthogonal). So PREDICTION: every quadratic invariant gives the closed four NO worth beyond four single
  roots (pairs: 0 exchange pairs, 0 bracket pairs); the four's worth cannot be quadratic. The cross terms of [v, v~]
  depend on the phases of the members where two pairs have the same difference (p - n = c in every slot): I expect a
  range, not a number, for those clusters.
- Exchange sign: on e_a (x) e_b with <a,b> = +1 the two-body Casimir has the exchange term +1 (symmetric 2,
  antisymmetric 0), by hand from the cocycle; to be checked by matrices.

## 3. What joins next
- By hand (to be checked): a fifth root r has products x_i with the four members with sum x_i = 2<r,h> and
  sum x_i^2 <= 4 (the members are orthogonal). So r is linked to all four only if r is one of the 16 half sums
  (the D4's other roots); among nucleon roots none. A fifth nucleon root AT the place (<r,h> = 1) has (1,1,0,0) or
  (1,1,1,-1): at least two exchange pairs. One not at the place: (0,0,0,0), (1,-1,0,0) or (1,1,-1,-1).
  The pair sum rises by 2<r,h> >= 0: never falls. But the generated system grows a lot (D5 or more), so PREDICTION:
  there is NO obstruction to a fifth in the closure counts; the only exact 'no fifth' is in the signed pair sum and in
  'no fifth orthogonal at the same place'.
- Two fours: sum of cross products = <2h, 2h'> = 4 at two places, fixed. I do not know the split into -1 and +1 pairs.
  A closed three with one root in each of three fours: NONE (day sums -3 -3 -3). So between nucleon fours everything is
  pairwise; three fours hold nothing that pairs do not, unless new closed fours appear in the union (do not know).
- Coarse layer (fours as pixels of 2 E8, bracket carried over): one coarse edge is one chronon and carries no
  bracket; a coarse triangle one closed three; a tetrahedron four. Counts for u mutually adjacent: C(u,3).
  GUIDE prediction: measured B - u B(He-4) for u = 3, 4 goes about 1 : 2 (CRY-1892's flat link), so triangles (1 : 4)
  MISS at oxygen by a factor 2 and 'edges that lie in a triangle' (0, 3, 6) fit; that is a rule of counting, and the
  bracket's own count is the triangle. I expect to have to report this as a miss of the bracket count.

## 4. Saturation
- All products -1: at most 3, and then a + b + c = 0 (by hand: |a+b+c|^2 = 0; a fourth would have product -3 with 0).
- Products in {-1, 0}: at most 12 = four orthogonal closed threes (4 A2 inside E8), by the lemma on obtuse sets
  (a component is independent or has one relation; a component with a relation has rank >= 2).
- Neighbours (product -1) of one root in such a set: at most 4, mutually orthogonal, and four only when they sum to
  -2a (a closed four about the opposite root); 2 if two of them are linked (then the three are closed).
  With +1 allowed there is no bound but 56.
- For a nucleon root: do not know how many nucleon roots have product -1 with it; guess 3 (one for each place it is at).
