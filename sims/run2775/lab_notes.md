# Run 2775: the order of the nine reflections, the obvious or all

The owner (16 Dec): "the order of 9 reflections. Why did we pick that one? One of our main tenets ... is either the obvious
or all." And, mid-run: "scan all 256 and see how the labels change, and maybe we learn something".

Package: `src/python/physics/math/e8/orders.py`; tests `src/python/physics/tests/math/e8/test_orders.py` (Level 1,
about 25 s); `observer/dictionary.check` takes a `read=` reading (default unchanged) and a reading's `triality` if it
has one. Raw numbers: `out.txt`.

## Searched first

`registry.py find` on "order reflections", "256 orders", "bipartite Coxeter", "out from the hub", "order conjugate
theta"; `seen.py order of reflections`. Read whole: CRY-246 (the 256 days are the corners of one box; "out from the
hub, by our rule of the obvious or all"), CRY-258 (orders that agree at every join give the same tick; the two
classes), CRY-1014, CRY-1100 (96/160), CRY-1560 (label-free facts in all 256; g fixes theta; 128 partitions),
CRY-1615 (a root's T varies with the order), CRY-1623 (lepton link counts depend on the order with the labels
fixed), CRY-1634 (the standard tick is s_0 (c_A4 c_A2 c_A1) s_4), CRY-1685.
New here relative to CRY-1560: the label-free facts as a package test over all 256 (26 facts); the dictionary
checked in every order, carried and as written; the obvious orders by name with what each changes; the owner's scan of
the names; the reverse order and the stack's sign.

## Tested (targets first, seen red: ImportError, then two failures fixed in the module)

1. "All": 26 label-free facts identical in all 256 orders.
2. "All", for names: the dictionary carried with g holds in all 256; the dictionary as written holds in all 256
   (expected failure).
3. "Obvious": the bipartite element, out from the hub, in to the closing node, the literal s_0 ... s_8; the order in
   use is the bipartite element (expected failure); the order in use has a reason no other has.
4. The size-two bit and the reverse order.
5. The owner's scan: every order names every root by what its own tick reads, no carrying.

## Predictions (before)

- (P1) all 26 label-free facts hold in all 256. Held.
- (P2) the carried dictionary holds everywhere; the written one only where b_o = b. Held: 2 of 256.
- (P3) every obvious order other than the hub's moves the classes and fails the written names. Held.
- (P4) no order hands a name its conjugate's roots. Held (0 of 256 for every name).
- (P5) the 96/160 of CRY-1100 would show as an intrinsic sign. FAILED: no intrinsic sign tried gives 96/160 (below).

## Results

The conjugators: from out from the hub, flipping a source or a sink k != 8 is conjugation by s_k (k = 1..7 fix theta;
k = 0 by -s_theta, which fixes theta); this reaches all 256, so every tick is
    w_o = g w g^-1,  g theta = theta,  g^T C g = C,  bits_o(a) = bits(g^-1 a),  b_o = g b.

Label-free (26 facts, the same in all 256): order 30; polynomial Phi1 Phi2 Phi3 Phi5; ring lengths 2,3,5,6,10,15,30
on 2,6,30,12,40,90,60 roots; 23 rings; count classes; <b,b> = 30, w b = b, b primitive; theta (14,16), f(theta) = +1;
bit histogram; mean square bit 1/2; gain histogram (1,56,126,56,1); 60 size-two roots on theta's rings, one such tick
a day; day sums; 10 straight movers; f = 0 as 2 + 6 + 20; class a function of |f|; bits steady plus periods 2, 3, 5;
clock spaces 0, 2, 6, 20 roots; one closing pair with |<gamma, theta>| = 1; the ring of nine (order 9; 26 x 9 + 2 x 3);
alternating sums.

The dictionary as written reads hypercharge off a fixed direction, the standard day vector:
    Y(a) = -<a, b>/6,   while the order's tick reads   Y_o(a) = -<a, b_o>/6 = -<g^-1 a, b>/6.
128 distinct b_o (an order and its reverse share one), so the written names agree with the order's own readings in
exactly 2 orders, out from the hub and its reverse; elsewhere hypercharge alone fails on 114 to 226 of 240 roots.

The obvious orders against the one in use:

| order | sources / sinks | same classes | day vector b_o | written names wrong | stack sign |
|---|---|---|---|---|---|
| out from the hub (in use) | 4 / 0,1,2 | yes | (3,6,8,15,10,6,3,1) | 0 | +1 |
| bipartite (class of 0 first) | 0,2,3,5,7 / 1,4,6,8 | no | (1,0,0,3,0,2,0,1) | 210 | -1 |
| literal s_0...s_8 (out from 8) | 8 / 0,1,2 | no | (-5,-6,-8,-9,-5,-2,0,1) | 216 | +1 |
| in to the closing node (1..8,0) | 1,2 / 0 | no | (7,9,12,15,10,6,3,1) | 180 | +1 |

No label-free fact changes under any of them. The diagram names 20 orders by its shape (out from each of 9 nodes,
in to each, and the bipartite pair); "out from the hub" is the only one whose single source is the one node of E9's
tree with three joins, and the only one in which w = s_0 (c_A4 c_A2 c_A1) s_4.

The owner's scan (each order names its roots by its own tick's (Y, |T3|, colour); 256 orders):

| name | roots | same roots as the order in use | other roots | other count | conjugate's roots |
|---|---|---|---|---|---|
| Q, Qbar | 30 | 2 | 254 | 0 | 0 |
| d, d^c | 30 | 2 | 254 | 0 | 0 |
| u, u^c | 15 | 2 | 254 | 0 | 0 |
| L, Lbar | 20 | 2 | 254 | 0 | 0 |
| e, e^c | 5 | 2 | 254 | 0 | 0 |
| X | 12 | 2 | 254 | 0 | 0 |
| ring | 20 | 2 | 254 | 0 | 0 |
| gluon | 6 | 8 | 248 | 0 | 0 |
| W | 2 | 32 | 224 | 0 | 0 |

- The order-own names are exactly the names carried by g, root by root (checked): so every count, ring and class
  is the same; only which roots carry a name moves. 128 partitions of the roots into classes, as CRY-1560.
- No name is stable across all 256. The W pair is kept in 32 orders, the neutral gluons' six in 8.
- No order swaps particle with antiparticle as a whole name. Root by root, the commonest relabelling is Q <-> Qbar
  (1148 root-orders each way), then d <-> d^c (1138); conjugate pairs are 6616 of 52868 relabellings (12.5 percent):
  a mixing, not a swap.
- "Better" labels: with the written names, only the order in use and its reverse split no name across classes
  (the rest split 9, 12 or 13 of 14) and only they have all 23 rings inside one name (the rest 0 to 5). That is by
  construction (the written names were made in that order), not a new reason.
- The 96/160 sign of CRY-1100: not reproduced by any intrinsic sign tried: sign <b_o, b> gives 128 / 122 / 6 zero,
  sign <b_o, rho> 184 / 72, b_o >= 0 140 / 116, the stack sign 128 / 128. In the package <b_o, theta> = +1 in all
  256 (b_o = sum w_o^-t theta); the 96/160 is batch 12's orientation of b_T against its objects, a convention, as
  CRY-1100's own note says. The sign the order carries is the stack's: the reverse order is the inverse tick, same
  rings, same b, same names; its stack level moves by +f where the other's moves by -f (128 / 128). It swaps no
  name; particle and antiparticle would swap only if charge were read off the stack's level, not off the bits.

Verdict, the tenets:
- "All" holds for everything read off counts, rings and bits, and for the dictionary carried by g.
- "All" fails for the dictionary as written: its names are fixed directions (math.kind CS5, CSB5) set in the order
  in use. What the order puts in is exactly one vector, the day vector b (128 choices, the corners of CRY-246's box,
  up to sign); everything named follows from it and the conjugator g.
- "Obvious": the order in use is not the bipartite element (the theory's canonical one); its reason is the hub: the
  only order out from the one node with three joins, the tick as the hub's reflection, then the three arms, then the
  closing node. That is a reason no other order has, so the package meets "obvious" with the hub as the named choice.

## Slips

- The conjugator search first passed join signs where an order was wanted (KeyError); fixed.
- dictionary.check read triality off the written labels even for carried names: 128 colour misfits in order
  0..8; the reading now carries triality by g (like the hand). Both the hand and triality are not read off the tick.

## Limits

- The hand and the triality are carried by g, not read off the order's tick; Y, T3, Q and colour are read off it.
- The 96/160 split is left as batch 12's convention; no intrinsic quantity found that gives it.
- "Out from the hub" is the hub's choice; that the hub is the right node (and not, say, in to the closing node, the
  storeys' own numbering) is argued, not forced.
