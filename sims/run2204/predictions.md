# Run 2204: predictions (written before run.py was run)

Searched first: registry.py find (holon atom frame; surface nucleus logistic), seen.py (periodic table frame 120;
tensor power 248 hydrogen level). Relevant: CRY-1987 (248^k holds levels up to n = k + 1; top multiplicities
12, 146, 1800, ...), CRY-1988 (one E8 holds n = 1..4 at most, over all so(4) in so(16)), CRY-2005 (the 248 under
both SO(4)s), CRY-1868/1883/1887 (place counts), CRY-1992 (oscillator shell = Sym^N of (1/2,1/2)), CRY-1998
(Madelung groups), CRY-1993/2200 (Woods-Saxon on the walk). No record has: k_min forced by a grading bound,
periods in holons, the 120 of a frame against Madelung's 120 piece by piece, heights against shells, a surface share.

## (1) Holons per level
- P1a (by hand, firm): every SO(4) piece of the 248 has j1 + j2 <= 1, so 248^(x)k has j1 + j2 <= k; (j,j) needs
  2j = n - 1 <= k. Hence k_min(n) = n - 1 for n >= 2 (n = 1: k = 0, and any k >= 1 also holds (0,0)).
  At k = n - 1 only (1,0), (0,1), (1/2,1/2) factors can contribute, with as many (1,0) as (0,1).
- P1b: with the 12 (1/2,1/2) only, (j,j) sits in the k-th power iff k >= n - 1 and k = n - 1 mod 2.
- P1c: top multiplicities at k = n - 1 reproduce CRY-1987: 12, 146, 1800, 22470, 283752, (k = 6 new).
  The share from pure (1/2,1/2)^k: 12^k of them (k = 2: 144 of 146).
- P1d: periods 1..7 in holons, Madelung-group picture (group k ~ level ceil(k/2)): 0, 1, 1, 2, 2, 3, 3;
  principal-n picture (period P reaches n = P): 0, 1, 2, 3, 4, 5, 6. They differ from period 3 on.
- P1e (the picture): NOT forced. The nucleus's oscillator shell N is Sym^N (1/2,1/2) (CRY-1992), which needs N
  holons by the same bound; under the diagonal SO(3) a shell N (l up to N) also needs N holons. The nucleus fits one
  E8 only by the place grading (roots, CRY-1883), not as SO(4) or SO(3) multiplets. So "nucleus inside, atom across"
  is a reading that depends on which grading is called the nucleus's.

## (2) The frame
- P2a: affine E8 marks (null vector of the affine Cartan matrix) 1, 2, 3, 4, 5, 6, 4, 2, 3; squares sum to 120.
- P2b: NO piecewise matching with the Madelung sizes 2, 2, 8, 8, 18, 18, 32, 32: nine squared marks against eight
  groups; one 1 among the squares, so neither 2 x (1, 1, ...) nor a grouping to 2, 2 exists. Only the total.
  Seen beside it: squared marks without 25 and 36 = {1, 4, 4, 9, 9, 16, 16} = Madelung's halves minus one 1.
- P2c: positive roots of E8 (120) by height, grouped from the top: 2, 2, 8, 8 come out, 18 fails (16, then 21).
  From the bottom it fails at once (8 roots of height 1).
- P2d: all 240 by |height| from the top, against the oscillator shells halved 1, 3, 6, 10, 15, ...: holds through 10,
  fails at 15 (heights 17..14 give 16).
- P2e: the slabs (E_n roots cumulative 2, 4, 8, 20, 40, 72, 126, 240) share 2, 8, 20, 40, 240 with the oscillator
  (known: CRY-1883) and E_n's positive roots 1, 2, 4, 10, 20, 36, 63, 120 share 2, 4, 20, 120 with Madelung's A.
- P2f (seen by hand): a day 30 = 1 + 4 + 9 + 16 = hydrogen's orbitals through n = 4 (CRY-1988's limit of one E8);
  60 with spin; 4 days = 120 = 2 x 60 = Madelung through k = 8. A count match, a lead.

## (3) The surface
- P3a: for the nucleus closed at n places, inside = roots on the first n - 1 places: f(n) = osc(n-1)/osc(n)
  = (n - 1)/(n + 2); surface 3/(n + 2) (the sphere's 3d/R with R = n + 2, d = 1, to first order). Half-way at n = 4
  (osc 40: inside 20 = surface 20).
- P3b: f(n) is NOT a logistic in a linear phi (its logit ln((n-1)/3) is not linear in n). It IS the modem's
  omega(phi) exactly at phi = (1/2) ln((n-1)/3), u = tanh phi = (n - 4)/(n + 2): trivially, since any Moebius ratio is.
- P3c: the whole-E8 profile osc(n)/240 is not a logistic in linear n (logit differences shrink then grow; the edge at
  n = 8 is hard). Best linear stretch in the middle, slope ~ 0.75 per place: a guide only.
- P3d: no count gives a/R or r_v = 0.80..0.85 in a natural way (spin-orbit/oscillator shell ratios run 0.67..0.81;
  this is a reading at most).
